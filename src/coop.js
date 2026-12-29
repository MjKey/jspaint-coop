// src/coop.js
/* global $app, $canvas, $canvas_area, $goal_image, $status_area, $status_similarity, goal_canvas, goal_ctx, magnification, main_canvas, main_ctx */
import { calculate_similarity, undoable } from "./functions.js";
import { $G, debounce, get_help_folder_icon, make_canvas, to_canvas_coords } from "./helpers.js";

const CHUNK_SIZE = 24000; // безопасный размер чанка для AP WebSocket
const CHUNK_BATCH_SIZE = 4;
const CHUNK_INTERVAL_MS = 15;
const CHUNK_TTL_MS = 30000;
const CURSOR_THROTTLE_MS = 80;
const HEARTBEAT_INTERVAL_MS = 15000;
const REAPER_INTERVAL_MS = 5000;
const PEER_TIMEOUT_MS = 45000;
const CURSOR_IDLE_MS = 10000;
const HELLO_RETRY_MS = 2500;
const OFFER_STAGGER_MS = 350;
const CREATOR_CONFIRM_MS = 1200;
const SIM_EPSILON = 0.001;
const TENURE_TIE_MS = 1500;

const peerId = `${Date.now().toString(36)}-${Math.random().toString(36).slice(2, 8)}`;
const myColor = `hsl(${Math.floor(Math.random() * 360)}, 75%, 50%)`;

const cursorImage = new Image();
cursorImage.src = "images/cursors/default.png";

let apClient = null;
let roomTag = null;
let roomCode = "";
let isApplyingRemoteCanvas = false;
let isApplyingRemoteGoal = false;
let initialSyncDone = false;
let localStateAuthoritative = false;
let remoteGoalApplySeq = 0;
let prevSnapshotCanvas = null;
let $statusCoop = null;
let cursorLastSent = 0;
let sendQueue = [];
let sendQueueTimer = null;
let helloTimer = null;
let helloRetryTimer = null;
let heartbeatTimer = null;
let reaperTimer = null;
let creatorConfirmTimer = null;
let joinedRoomPerfAt = 0;
let isRoomCreator = false;
let lastCanvasEditAt = 0;
let byeSent = false;
let isProcessingRemotePatch = false;

const peers = new Map(); // peerId -> { name, color, $cursor, lastSeen, lastCursorMove }
const chunkBuffers = new Map(); // msgId -> { parts: [], received: 0, total: 0, createdAt }
const remotePatchQueue = []; // сериализованная FIFO-очередь удалённых патчей
const pendingOfferTimers = new Map(); // targetId -> timeoutId

// --- Вспомогательные функции ---

function getCurrentSimilarity() {
	const result = calculate_similarity?.();
	if (typeof result === "number" && !Number.isNaN(result)) {
		return result;
	}
	const text = $status_similarity?.text() || "";
	const match = text.match(/([\d.]+)/);
	return match ? parseFloat(match[1]) : 0;
}

function isCanvasBlank(canvas) {
	const ctx = canvas.getContext("2d");
	const { data } = ctx.getImageData(0, 0, canvas.width, canvas.height);
	if (data.length < 4) return true;
	const r0 = data[0], g0 = data[1], b0 = data[2], a0 = data[3];
	for (let i = 4; i < data.length; i += 4) {
		if (data[i] !== r0 || data[i + 1] !== g0 || data[i + 2] !== b0 || data[i + 3] !== a0) {
			return false;
		}
	}
	return true;
}

function computeCanvasHash(canvas) {
	const ctx = canvas.getContext("2d");
	const { data } = ctx.getImageData(0, 0, canvas.width, canvas.height);
	// 32-bit FNV-1a с учётом размеров холста
	let hash = 0x811c9dc5;
	hash = Math.imul(hash ^ canvas.width, 0x01000193);
	hash = Math.imul(hash ^ canvas.height, 0x01000193);
	for (let i = 0; i < data.length; i++) {
		hash ^= data[i];
		hash = Math.imul(hash, 0x01000193);
	}
	return (hash >>> 0).toString(16);
}

function captureSnapshot() {
	if (!prevSnapshotCanvas) {
		prevSnapshotCanvas = make_canvas(main_canvas.width, main_canvas.height);
	} else if (
		prevSnapshotCanvas.width !== main_canvas.width ||
		prevSnapshotCanvas.height !== main_canvas.height
	) {
		prevSnapshotCanvas.width = main_canvas.width;
		prevSnapshotCanvas.height = main_canvas.height;
	}
	prevSnapshotCanvas.ctx.clearRect(0, 0, prevSnapshotCanvas.width, prevSnapshotCanvas.height);
	prevSnapshotCanvas.ctx.drawImage(main_canvas, 0, 0);
}

function computeDiffPatch() {
	const w = main_canvas.width;
	const h = main_canvas.height;

	if (!prevSnapshotCanvas) {
		captureSnapshot();
		return null;
	}

	// Если холст расширился (Progressive Canvas Width/Height), сохраняем старый снимок
	if (prevSnapshotCanvas.width !== w || prevSnapshotCanvas.height !== h) {
		const resized = make_canvas(w, h);
		resized.ctx.fillStyle = "#ffffff";
		resized.ctx.fillRect(0, 0, w, h);
		resized.ctx.drawImage(prevSnapshotCanvas, 0, 0);
		prevSnapshotCanvas = resized;
	}

	const curr = main_ctx.getImageData(0, 0, w, h).data;
	const prev = prevSnapshotCanvas.ctx.getImageData(0, 0, w, h).data;

	let minX = w, minY = h, maxX = -1, maxY = -1;
	for (let y = 0; y < h; y++) {
		const rowOffset = y * w * 4;
		for (let x = 0; x < w; x++) {
			const i = rowOffset + x * 4;
			if (
				curr[i] !== prev[i] ||
				curr[i + 1] !== prev[i + 1] ||
				curr[i + 2] !== prev[i + 2] ||
				curr[i + 3] !== prev[i + 3]
			) {
				if (x < minX) minX = x;
				if (x > maxX) maxX = x;
				if (y < minY) minY = y;
				if (y > maxY) maxY = y;
			}
		}
	}

	if (maxX < minX) return null; // изменений нет

	const rw = maxX - minX + 1;
	const rh = maxY - minY + 1;

	// Прозрачный холст: копируем ТОЛЬКО изменившиеся пиксели
	const diffCanvas = make_canvas(rw, rh);
	const diffImg = diffCanvas.ctx.createImageData(rw, rh);
	const d = diffImg.data;

	for (let dy = 0; dy < rh; dy++) {
		const srcRow = (minY + dy) * w * 4;
		const dstRow = dy * rw * 4;
		for (let dx = 0; dx < rw; dx++) {
			const si = srcRow + (minX + dx) * 4;
			if (
				curr[si] !== prev[si] ||
				curr[si + 1] !== prev[si + 1] ||
				curr[si + 2] !== prev[si + 2] ||
				curr[si + 3] !== prev[si + 3]
			) {
				const di = dstRow + dx * 4;
				d[di] = curr[si];
				d[di + 1] = curr[si + 1];
				d[di + 2] = curr[si + 2];
				d[di + 3] = curr[si + 3];
			}
		}
	}

	diffCanvas.ctx.putImageData(diffImg, 0, 0);

	// Обновляем prevSnapshotCanvas только отправленными пикселями
	prevSnapshotCanvas.ctx.drawImage(diffCanvas, minX, minY);

	return {
		x: minX,
		y: minY,
		full: false,
		data: diffCanvas.toDataURL("image/png"),
	};
}

function updateStatusBadge() {
	if (!$statusCoop) return;
	const count = peers.size + 1;
	$statusCoop.text(`Co-op [${roomCode}]: ${count}`);
	const myName = apClient?.name ? `Вы (${apClient.name})` : "Вы";
	const names = [myName, ...Array.from(peers.values()).map((p) => p.name || "Player")];
	$statusCoop.attr("title", `В комнате: ${names.join(", ")}`);
}

// --- Транспорт поверх AP Bounce (с чанкингом и очередью отправки) ---

function canSendBounce() {
	return Boolean(apClient && roomTag && apClient.authenticated !== false);
}

function safeBounce(packet) {
	if (!canSendBounce()) return false;
	try {
		apClient.bounce({ tags: [roomTag] }, packet);
		return true;
	} catch (err) {
		console.warn("[Co-op] Bounce failed:", err);
		return false;
	}
}

function pumpSendQueue() {
	if (!canSendBounce() || sendQueue.length === 0) {
		sendQueueTimer = null;
		return;
	}
	const batch = sendQueue.splice(0, CHUNK_BATCH_SIZE);
	for (const item of batch) {
		if (!safeBounce(item.packet)) {
			sendQueue = [];
			sendQueueTimer = null;
			return;
		}
	}
	if (sendQueue.length > 0) {
		sendQueueTimer = setTimeout(pumpSendQueue, CHUNK_INTERVAL_MS);
	} else {
		sendQueueTimer = null;
	}
}

function sendCoopMessage(payload, category = null) {
	if (!canSendBounce()) return;
	if (category) {
		sendQueue = sendQueue.filter((item) => item.category !== category);
	}
	const serialized = JSON.stringify(payload);

	if (serialized.length <= CHUNK_SIZE) {
		safeBounce({
			coop: true,
			peerId,
			sender: apClient.name,
			payload,
		});
		return;
	}

	const msgId = `${peerId}-${Date.now().toString(36)}-${Math.random().toString(36).slice(2, 6)}`;
	const total = Math.ceil(serialized.length / CHUNK_SIZE);
	for (let idx = 0; idx < total; idx++) {
		const chunk = serialized.slice(idx * CHUNK_SIZE, (idx + 1) * CHUNK_SIZE);
		sendQueue.push({
			category,
			packet: {
				coop: true,
				peerId,
				sender: apClient.name,
				chunk: { msgId, idx, total, data: chunk },
			},
		});
	}
	if (!sendQueueTimer) {
		pumpSendQueue();
	}
}

function pruneChunkBuffers() {
	const now = Date.now();
	for (const [msgId, entry] of chunkBuffers.entries()) {
		if (now - entry.createdAt > CHUNK_TTL_MS) {
			chunkBuffers.delete(msgId);
		}
	}
}

function cancelPendingOffer(targetId) {
	if (!targetId) return;
	const tid = pendingOfferTimers.get(targetId);
	if (tid !== undefined) {
		clearTimeout(tid);
		pendingOfferTimers.delete(targetId);
	}
}

function handleBouncePacket(packet, data) {
	if (!roomTag || !packet?.tags?.includes(roomTag)) return;
	if (!data?.coop || data.peerId === peerId) return;

	if (data.chunk) {
		pruneChunkBuffers();
		const { msgId, idx, total, data: chunkStr } = data.chunk;
		if (!msgId || !Number.isInteger(idx) || !Number.isInteger(total) || idx < 0 || idx >= total || total <= 0) {
			return;
		}
		let entry = chunkBuffers.get(msgId);
		if (!entry) {
			entry = { parts: new Array(total), received: 0, total, createdAt: Date.now() };
			chunkBuffers.set(msgId, entry);
		}
		if (entry.parts[idx] === undefined) {
			entry.parts[idx] = chunkStr;
			entry.received++;
		}
		if (entry.received === entry.total) {
			chunkBuffers.delete(msgId);
			try {
				const payload = JSON.parse(entry.parts.join(""));
				handleCoopPayload(data.peerId, data.sender, payload);
			} catch (err) {
				console.error("[Co-op] Failed to parse reassembled message:", err);
			}
		}
		return;
	}

	if (data.payload) {
		handleCoopPayload(data.peerId, data.sender, data.payload);
	}
}

// --- Применение удалённых данных (сериализованная FIFO-очередь) ---

function enqueueRemotePatch(uri, x = 0, y = 0, isFull = false) {
	if (!uri) return;
	if (isFull) {
		for (let i = remotePatchQueue.length - 1; i >= 0; i--) {
			if (!remotePatchQueue[i].isFull) {
				remotePatchQueue.splice(i, 1);
			}
		}
	}
	remotePatchQueue.push({ uri, x, y, isFull });
	processNextRemotePatch();
}

function processNextRemotePatch() {
	if (isProcessingRemotePatch || window.pointer_active || remotePatchQueue.length === 0) return;

	const item = remotePatchQueue.shift();
	isProcessingRemotePatch = true;

	const img = new Image();
	img.onload = () => {
		// Если игрок успел зажать мышь, пока картинка декодировалась — возвращаем патч в начало очереди
		if (window.pointer_active) {
			remotePatchQueue.unshift(item);
			isProcessingRemotePatch = false;
			return;
		}

		isApplyingRemoteCanvas = true;
		try {
			undoable({
				name: "Co-op Sync",
				icon: get_help_folder_icon("p_database.png"),
			}, () => {
				if (item.isFull) {
					if (!window.transparency) {
						main_ctx.fillStyle = "#ffffff";
						main_ctx.fillRect(0, 0, main_canvas.width, main_canvas.height);
					} else {
						main_ctx.clearRect(0, 0, main_canvas.width, main_canvas.height);
					}
				}
				main_ctx.drawImage(img, item.x, item.y);
			});

			// Не трогаем неотправленные локальные штрихи — дорисовываем в снимок только чужие пиксели
			if (item.isFull || !prevSnapshotCanvas) {
				captureSnapshot();
			} else {
				prevSnapshotCanvas.ctx.drawImage(img, item.x, item.y);
			}
		} finally {
			isApplyingRemoteCanvas = false;
			isProcessingRemotePatch = false;
			processNextRemotePatch();
		}
	};
	img.onerror = () => {
		console.warn("[Co-op] Failed to decode remote patch image.");
		isProcessingRemotePatch = false;
		processNextRemotePatch();
	};
	img.src = item.uri;
}

function applyRemoteGoal(uri, isCustom = true) {
	if (!uri) return Promise.resolve();
	const seq = ++remoteGoalApplySeq;
	return new Promise((resolve) => {
		const img = new Image();
		img.onload = () => {
			if (seq !== remoteGoalApplySeq) {
				resolve();
				return;
			}
			isApplyingRemoteGoal = true;
			try {
				goal_ctx.clearRect(0, 0, goal_canvas.width, goal_canvas.height);
				goal_ctx.drawImage(img, 0, 0, goal_canvas.width, goal_canvas.height);
				window.goal_is_custom = isCustom;
				const el = $goal_image[0];
				if (el && el.getAttribute("src") !== uri) {
					el._skip_next_onload = true;
					$goal_image.attr("src", uri);
				}
				calculate_similarity?.();
				$G.triggerHandler("save-goal");
			} finally {
				isApplyingRemoteGoal = false;
				resolve();
			}
		};
		img.onerror = () => {
			console.warn("[Co-op] Failed to decode remote goal image.");
			resolve();
		};
		img.src = uri;
	});
}

function shouldPreferRemote(remoteSim, localSim, payload) {
	// Приоритет 1: лучший по сходству
	if (remoteSim > localSim + SIM_EPSILON) return true;
	if (localSim > remoteSim + SIM_EPSILON) return false;

	// Приоритет 2: от создателя кооп-комнаты (далее — кто дольше в комнате)
	const remoteCreator = Boolean(payload.isRoomCreator);
	if (remoteCreator && !isRoomCreator) return true;
	if (isRoomCreator && !remoteCreator) return false;

	const localTenure = joinedRoomPerfAt ? Math.max(0, performance.now() - joinedRoomPerfAt) : 0;
	const remoteTenure = Number(payload.roomTenureMs) || 0;
	if (remoteTenure > localTenure + TENURE_TIE_MS) return true;
	if (localTenure > remoteTenure + TENURE_TIE_MS) return false;

	// Приоритет 3: последний изменённый (при полном равенстве берём входящий)
	const remoteMod = Number(payload.lastModifiedAt) || 0;
	if (remoteMod > lastCanvasEditAt) return true;
	if (lastCanvasEditAt > remoteMod) return false;

	return true;
}

// --- Курсоры напарников и обслуживание комнаты ---

function ensurePeer(id, name, color) {
	let peer = peers.get(id);
	const now = Date.now();
	if (!peer) {
		const $wrapper = $("<div>").addClass("user-cursor coop-cursor").css({
			position: "absolute",
			left: 0,
			top: 0,
			zIndex: 10,
			pointerEvents: "none",
			display: "none",
		}).appendTo($app);

		const cursorCanvas = make_canvas(24, 24);
		const drawCursor = () => {
			cursorCanvas.width = cursorImage.width || 16;
			cursorCanvas.height = cursorImage.height || 16;
			const ctx = cursorCanvas.ctx;
			ctx.fillStyle = color || "#ff3b30";
			ctx.fillRect(0, 0, cursorCanvas.width, cursorCanvas.height);
			ctx.globalCompositeOperation = "multiply";
			ctx.drawImage(cursorImage, 0, 0);
			ctx.globalCompositeOperation = "destination-atop";
			ctx.drawImage(cursorImage, 0, 0);
		};
		if (cursorImage.complete) drawCursor();
		else $(cursorImage).one("load", drawCursor);

		const $label = $("<span>").text(name || "Player").css({
			position: "absolute",
			left: "14px",
			top: "12px",
			background: color || "#ff3b30",
			color: "#fff",
			fontSize: "10px",
			padding: "1px 4px",
			borderRadius: "2px",
			whiteSpace: "nowrap",
			fontFamily: "sans-serif",
		});

		$wrapper.append(cursorCanvas, $label);
		peer = { name, color, $cursor: $wrapper, lastSeen: now, lastCursorMove: 0 };
		peers.set(id, peer);
		updateStatusBadge();
	} else {
		if (name && peer.name !== name) {
			peer.name = name;
			updateStatusBadge();
		}
		if (color) peer.color = color;
	}
	peer.lastSeen = now;
	return peer;
}

function updatePeerCursor(id, name, color, x, y, away) {
	const peer = ensurePeer(id, name, color);
	if (away) {
		peer.$cursor.hide();
		return;
	}
	peer.lastCursorMove = Date.now();
	const rect = main_canvas?.getBoundingClientRect?.() || window.canvas_bounding_client_rect;
	if (!rect) return;
	const left = rect.left + magnification * x;
	const top = rect.top + magnification * y;
	const areaRect = (typeof $canvas_area !== "undefined" && $canvas_area?.[0]?.getBoundingClientRect)
		? $canvas_area[0].getBoundingClientRect()
		: null;
	if (areaRect && (left < areaRect.left || left > areaRect.right || top < areaRect.top || top > areaRect.bottom)) {
		peer.$cursor.hide();
		return;
	}
	peer.$cursor.css({
		display: "block",
		left,
		top,
	});
}

function reapPeers() {
	const now = Date.now();
	let changed = false;
	for (const [id, peer] of peers.entries()) {
		if (now - peer.lastSeen > PEER_TIMEOUT_MS) {
			peer.$cursor.remove();
			peers.delete(id);
			changed = true;
		} else if (peer.lastCursorMove && now - peer.lastCursorMove > CURSOR_IDLE_MS) {
			peer.$cursor.hide();
		}
	}
	if (changed) {
		updateStatusBadge();
	}
}

// --- Обработка входящих сообщений ---

function sendHello() {
	if (!canSendBounce()) return;
	sendCoopMessage({
		type: "hello",
		color: myColor,
		blank: isCanvasBlank(main_canvas),
		customGoal: Boolean(window.goal_is_custom),
		isRoomCreator,
		roomTenureMs: Math.max(0, Math.round(performance.now() - joinedRoomPerfAt)),
		lastModifiedAt: lastCanvasEditAt,
		canvasHash: computeCanvasHash(main_canvas),
		goalHash: computeCanvasHash(goal_canvas),
	});
}

function sendStateOffer(targetId) {
	if (!canSendBounce()) return;
	const blank = isCanvasBlank(main_canvas);
	const customGoal = Boolean(window.goal_is_custom);
	sendCoopMessage({
		type: "state_offer",
		targetId,
		color: myColor,
		similarity: getCurrentSimilarity(),
		blank,
		customGoal,
		isRoomCreator,
		roomTenureMs: Math.max(0, Math.round(performance.now() - joinedRoomPerfAt)),
		lastModifiedAt: lastCanvasEditAt,
		canvasHash: computeCanvasHash(main_canvas),
		goalHash: computeCanvasHash(goal_canvas),
		canvas: blank ? null : main_canvas.toDataURL("image/png"),
		goal: customGoal ? goal_canvas.toDataURL("image/png") : null,
	}, `state_offer:${targetId}`);
}

function handleCoopPayload(fromId, senderName, payload) {
	ensurePeer(fromId, senderName, payload.color);

	switch (payload.type) {
		case "ping": {
			// ensurePeer уже обновил lastSeen
			break;
		}
		case "hello": {
			const localTenure = Math.max(0, Math.round(performance.now() - joinedRoomPerfAt));
			const remoteTenure = Number(payload.roomTenureMs) || 0;
			if (!initialSyncDone && creatorConfirmTimer && peers.size === 1 && peers.has(fromId) && localTenure > remoteTenure) {
				clearTimeout(creatorConfirmTimer);
				creatorConfirmTimer = null;
				isRoomCreator = true;
			}
			const localCustomGoal = Boolean(window.goal_is_custom);
			const remoteCustomGoal = Boolean(payload.customGoal);
			const localCanvasHash = computeCanvasHash(main_canvas);
			const localGoalHash = computeCanvasHash(goal_canvas);
			const alreadyInSync = Boolean(payload.canvasHash)
				&& payload.canvasHash === localCanvasHash
				&& ((!localCustomGoal && !remoteCustomGoal) || (Boolean(payload.goalHash) && payload.goalHash === localGoalHash));

			if (alreadyInSync) {
				cancelPendingOffer(fromId);
				sendCoopMessage({
					type: "state_ack",
					targetId: fromId,
					color: myColor,
					inSync: true,
					isRoomCreator,
					roomTenureMs: localTenure,
				});
				break;
			}

			// Детерминированный выбор ответчика без «владельца комнаты»:
			// если создатель вышел, следующий оставшийся участник автоматически получает rank 0
			const activeIds = [peerId, ...peers.keys()].filter((id) => id !== fromId).sort();
			const rank = Math.max(0, activeIds.indexOf(peerId));
			cancelPendingOffer(fromId);
			if (rank === 0) {
				sendStateOffer(fromId);
			} else {
				const tid = setTimeout(() => {
					pendingOfferTimers.delete(fromId);
					sendStateOffer(fromId);
				}, rank * OFFER_STAGGER_MS);
				pendingOfferTimers.set(fromId, tid);
			}
			break;
		}
		case "state_ack": {
			cancelPendingOffer(payload.targetId);
			if (!payload.targetId || payload.targetId === peerId) {
				const localTenure = joinedRoomPerfAt ? Math.max(0, performance.now() - joinedRoomPerfAt) : 0;
				if (payload.isRoomCreator || (Number(payload.roomTenureMs) || 0) > localTenure + TENURE_TIE_MS) {
					if (creatorConfirmTimer) {
						clearTimeout(creatorConfirmTimer);
						creatorConfirmTimer = null;
					}
					isRoomCreator = false;
				}
				if (payload.inSync) {
					initialSyncDone = true;
				}
			}
			break;
		}
		case "state_offer": {
			cancelPendingOffer(payload.targetId);
			if (payload.targetId && payload.targetId !== peerId) return;
			const localTenure = joinedRoomPerfAt ? Math.max(0, performance.now() - joinedRoomPerfAt) : 0;
			if (payload.isRoomCreator || (Number(payload.roomTenureMs) || 0) > localTenure + TENURE_TIE_MS) {
				if (creatorConfirmTimer) {
					clearTimeout(creatorConfirmTimer);
					creatorConfirmTimer = null;
				}
				isRoomCreator = false;
			}
			if (initialSyncDone || localStateAuthoritative) return;
			const localBlank = isCanvasBlank(main_canvas);
			const localCustomGoal = Boolean(window.goal_is_custom);
			const remoteCustomGoal = Boolean(payload.customGoal);
			const localSim = getCurrentSimilarity();

			if (payload.blank && !localBlank) {
				// У напарника пусто, у нас есть рисунок — отдаём наш
				initialSyncDone = true;
				if (localCustomGoal) broadcastGoal();
				broadcastFullCanvas();
			} else if (!payload.blank && localBlank) {
				// У нас пусто, у напарника есть рисунок — молча берём его
				initialSyncDone = true;
				if (payload.goal && (remoteCustomGoal || !localCustomGoal)) {
					applyRemoteGoal(payload.goal, remoteCustomGoal);
				}
				if (payload.canvas) {
					enqueueRemotePatch(payload.canvas, 0, 0, true);
				}
			} else if (payload.blank && localBlank) {
				// Оба холста пусты, но у кого-то может быть задан пользовательский референс
				if (remoteCustomGoal && !localCustomGoal && payload.goal) {
					initialSyncDone = true;
					applyRemoteGoal(payload.goal, true);
				} else if (!remoteCustomGoal && localCustomGoal) {
					initialSyncDone = true;
					broadcastGoal();
				}
			} else if (!payload.blank && !localBlank) {
				// Если холсты уже побайтно совпадают — ничего не перезаписываем
				if (payload.canvasHash && payload.canvasHash === computeCanvasHash(main_canvas)) {
					initialSyncDone = true;
					if (remoteCustomGoal && !localCustomGoal && payload.goal) {
						applyRemoteGoal(payload.goal, true);
					}
					break;
				}
				// Автоматическое разрешение: лучший по сходству > от создателя комнаты > последний
				initialSyncDone = true;
				if (shouldPreferRemote(payload.similarity || 0, localSim, payload)) {
					if (payload.goal && (remoteCustomGoal || !localCustomGoal)) {
						applyRemoteGoal(payload.goal, remoteCustomGoal);
					}
					if (payload.canvas) {
						enqueueRemotePatch(payload.canvas, 0, 0, true);
					}
				} else {
					localStateAuthoritative = true;
					if (localCustomGoal) broadcastGoal();
					broadcastFullCanvas();
				}
			}
			break;
		}
		case "patch": {
			enqueueRemotePatch(payload.data, payload.x, payload.y, payload.full);
			break;
		}
		case "goal": {
			const incomingCustom = payload.customGoal !== false;
			if (!incomingCustom && window.goal_is_custom) {
				break;
			}
			applyRemoteGoal(payload.data, incomingCustom);
			break;
		}
		case "cursor": {
			updatePeerCursor(fromId, senderName, payload.color, payload.x, payload.y, payload.away);
			break;
		}
		case "bye": {
			cancelPendingOffer(fromId);
			const peer = peers.get(fromId);
			if (peer) {
				peer.$cursor.remove();
				peers.delete(fromId);
				updateStatusBadge();
			}
			break;
		}
	}
}

// --- Отправка локальных изменений ---

function broadcastFullCanvas() {
	captureSnapshot();
	sendCoopMessage({
		type: "patch",
		x: 0,
		y: 0,
		full: true,
		data: main_canvas.toDataURL("image/png"),
	}, "full_canvas");
}

function broadcastGoal() {
	sendCoopMessage({
		type: "goal",
		customGoal: Boolean(window.goal_is_custom),
		data: goal_canvas.toDataURL("image/png"),
	}, "goal");
}

const sendDirtyPatchSoon = debounce(() => {
	if (isApplyingRemoteCanvas || !canSendBounce()) return;
	const patch = computeDiffPatch();
	if (!patch) return;
	sendCoopMessage({
		type: "patch",
		...patch,
	});
}, 80);

// --- Публичный API ---

export function initCoop(client, rawRoomCode) {
	cleanupCoop();

	const cleanCode = (rawRoomCode || "").trim();
	if (!cleanCode) return;

	apClient = client;
	roomCode = cleanCode;
	roomTag = `CoopPaint_${cleanCode}`;
	initialSyncDone = false;
	localStateAuthoritative = false;
	joinedRoomPerfAt = performance.now();
	isRoomCreator = false;
	lastCanvasEditAt = isCanvasBlank(main_canvas) ? 0 : Date.now();
	byeSent = false;
	remoteGoalApplySeq++;

	// Подписываемся на тег комнаты в Archipelago, не затирая существующие теги (TrapLink и т.д.)
	const existingTags = client.arguments?.tags || [];
	if (!existingTags.includes(roomTag)) {
		client.updateTags(existingTags.concat([roomTag]));
	}

	captureSnapshot();

	$statusCoop = $("<div>")
		.addClass("status-coordinates status-field inset-shallow")
		.appendTo($status_area);
	updateStatusBadge();

	client.socket.on("bounced", handleBouncePacket);

	$G.on("session-update.coop", () => {
		if (!isApplyingRemoteCanvas) {
			lastCanvasEditAt = Date.now();
			sendDirtyPatchSoon();
		}
	});

	$G.on("save-goal.coop", (_e, opts) => {
		if (isApplyingRemoteGoal) return;
		if (!window.goal_is_custom && !opts?.userInitiated) return;
		if (opts?.userInitiated) {
			localStateAuthoritative = true;
			initialSyncDone = true;
			remoteGoalApplySeq++;
		}
		broadcastGoal();
	});

	$G.on("session-imported.coop", () => {
		localStateAuthoritative = true;
		initialSyncDone = true;
		lastCanvasEditAt = Date.now();
		remoteGoalApplySeq++;
		remotePatchQueue.length = 0;
		captureSnapshot();
		broadcastGoal();
		broadcastFullCanvas();
	});

	$G.on("session-restored.coop", () => {
		if (!isCanvasBlank(main_canvas)) {
			lastCanvasEditAt = Date.now();
		}
		captureSnapshot();
	});

	$G.on("pointerup.coop", () => {
		setTimeout(processNextRemotePatch, 0);
	});

	$canvas.on("pointermove.coop", (e) => {
		const now = performance.now();
		if (now - cursorLastSent < CURSOR_THROTTLE_MS) return;
		cursorLastSent = now;
		const m = to_canvas_coords(e);
		sendCoopMessage({ type: "cursor", color: myColor, x: m.x, y: m.y, away: false });
	});

	$canvas.on("pointerleave.coop", () => {
		sendCoopMessage({ type: "cursor", color: myColor, x: 0, y: 0, away: true });
	});

	window.addEventListener("beforeunload", sendBye);
	window.addEventListener("pagehide", sendBye);

	// Представляемся комнате после небольшой задержки, чтобы тег успел примениться на сервере AP
	helloTimer = setTimeout(() => {
		helloTimer = null;
		sendHello();
	}, 400);

	// Если никто не ответил с первого раза (например, тег ещё применялся), пробуем ещё раз
	helloRetryTimer = setTimeout(() => {
		helloRetryTimer = null;
		if (peers.size === 0 && canSendBounce()) {
			sendHello();
		}
	}, HELLO_RETRY_MS);

	heartbeatTimer = setInterval(() => {
		if (canSendBounce()) {
			sendCoopMessage({ type: "ping", color: myColor });
		}
	}, HEARTBEAT_INTERVAL_MS);

	reaperTimer = setInterval(reapPeers, REAPER_INTERVAL_MS);

	// Если после приветствия в комнате никого нет — считаемся создателем комнаты
	creatorConfirmTimer = setTimeout(() => {
		creatorConfirmTimer = null;
		if (peers.size === 0 && !initialSyncDone) {
			isRoomCreator = true;
		}
	}, CREATOR_CONFIRM_MS);
}

function sendBye() {
	if (byeSent) return;
	if (!canSendBounce()) return;
	byeSent = true;
	sendCoopMessage({ type: "bye" });
}

export function cleanupCoop() {
	if (helloTimer) {
		clearTimeout(helloTimer);
		helloTimer = null;
	}
	if (helloRetryTimer) {
		clearTimeout(helloRetryTimer);
		helloRetryTimer = null;
	}
	if (heartbeatTimer) {
		clearInterval(heartbeatTimer);
		heartbeatTimer = null;
	}
	if (creatorConfirmTimer) {
		clearTimeout(creatorConfirmTimer);
		creatorConfirmTimer = null;
	}
	if (reaperTimer) {
		clearInterval(reaperTimer);
		reaperTimer = null;
	}
	if (sendQueueTimer) {
		clearTimeout(sendQueueTimer);
		sendQueueTimer = null;
	}
	for (const tid of pendingOfferTimers.values()) {
		clearTimeout(tid);
	}
	pendingOfferTimers.clear();
	sendQueue = [];

	if (apClient && roomTag) {
		try {
			if (apClient.authenticated !== false) {
				sendBye();
				const currentTags = apClient.arguments?.tags || [];
				if (currentTags.includes(roomTag)) {
					apClient.updateTags(currentTags.filter((t) => t !== roomTag));
				}
			}
		} catch (err) {
			console.warn("[Co-op] Cleanup error:", err);
		}
		apClient.socket.off("bounced", handleBouncePacket);
	}
	sendDirtyPatchSoon.cancel();
	$G.off(".coop");
	$canvas.off(".coop");
	window.removeEventListener("beforeunload", sendBye);
	window.removeEventListener("pagehide", sendBye);

	for (const peer of peers.values()) {
		peer.$cursor.remove();
	}
	peers.clear();
	chunkBuffers.clear();
	remotePatchQueue.length = 0;
	isProcessingRemotePatch = false;

	$statusCoop?.remove();
	$statusCoop = null;
	apClient = null;
	roomTag = null;
	roomCode = "";
	isApplyingRemoteCanvas = false;
	isApplyingRemoteGoal = false;
	initialSyncDone = false;
	localStateAuthoritative = false;
	isRoomCreator = false;
	joinedRoomPerfAt = 0;
	lastCanvasEditAt = 0;
	byeSent = false;
	remoteGoalApplySeq++;
}
