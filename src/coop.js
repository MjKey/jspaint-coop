// src/coop.js
/* global $app, $canvas, $goal_image, $status_area, $status_similarity, goal_canvas, goal_ctx, magnification, main_canvas, main_ctx */
import { $DialogWindow } from "./$ToolWindow.js";
import { calculate_similarity, undoable } from "./functions.js";
import { $G, debounce, get_help_folder_icon, make_canvas, to_canvas_coords } from "./helpers.js";

const CHUNK_SIZE = 24000; // безопасный размер чанка для AP WebSocket
const CHUNK_BATCH_SIZE = 4;
const CHUNK_INTERVAL_MS = 15;
const CHUNK_TTL_MS = 30000;
const CURSOR_THROTTLE_MS = 80;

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

const peers = new Map(); // peerId -> { name, color, $cursor, lastSeen }
const chunkBuffers = new Map(); // msgId -> { parts: [], received: 0, total: 0, createdAt }
const pendingRemotePatches = []; // очередь патчей, пришедших пока зажата мышь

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
}

// --- Транспорт поверх AP Bounce (с чанкингом и очередью отправки) ---

function pumpSendQueue() {
	if (!apClient || !roomTag || sendQueue.length === 0) {
		sendQueueTimer = null;
		return;
	}
	const batch = sendQueue.splice(0, CHUNK_BATCH_SIZE);
	for (const item of batch) {
		apClient.bounce({ tags: [roomTag] }, item.packet);
	}
	if (sendQueue.length > 0) {
		sendQueueTimer = setTimeout(pumpSendQueue, CHUNK_INTERVAL_MS);
	} else {
		sendQueueTimer = null;
	}
}

function sendCoopMessage(payload, category = null) {
	if (!apClient || !roomTag) return;
	if (category) {
		sendQueue = sendQueue.filter((item) => item.category !== category);
	}
	const serialized = JSON.stringify(payload);

	if (serialized.length <= CHUNK_SIZE) {
		apClient.bounce({ tags: [roomTag] }, {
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

// --- Применение удалённых данных ---

function queueOrApplyRemotePatch(uri, x = 0, y = 0, isFull = false) {
	if (window.pointer_active) {
		pendingRemotePatches.push({ uri, x, y, isFull });
		return;
	}
	applyRemoteImage(uri, x, y, isFull);
}

function flushPendingRemotePatches() {
	if (window.pointer_active || pendingRemotePatches.length === 0) return;
	const batch = pendingRemotePatches.splice(0, pendingRemotePatches.length);
	for (const p of batch) {
		applyRemoteImage(p.uri, p.x, p.y, p.isFull);
	}
}

function applyRemoteImage(uri, x = 0, y = 0, isFull = false) {
	const img = new Image();
	img.onload = () => {
		// Если игрок успел зажать мышь, пока картинка декодировалась — откладываем
		if (window.pointer_active) {
			pendingRemotePatches.push({ uri, x, y, isFull });
			return;
		}

		isApplyingRemoteCanvas = true;
		try {
			undoable({
				name: "Co-op Sync",
				icon: get_help_folder_icon("p_database.png"),
			}, () => {
				if (isFull) {
					main_ctx.clearRect(0, 0, main_canvas.width, main_canvas.height);
				}
				main_ctx.drawImage(img, x, y);
			});

			// Не трогаем неотправленные локальные штрихи — дорисовываем в снимок только чужие пиксели
			if (isFull || !prevSnapshotCanvas) {
				captureSnapshot();
			} else {
				prevSnapshotCanvas.ctx.drawImage(img, x, y);
			}

			calculate_similarity?.();
		} finally {
			isApplyingRemoteCanvas = false;
		}
	};
	img.src = uri;
}

function applyRemoteGoal(uri, isCustom = true) {
	if (!uri) return;
	const seq = ++remoteGoalApplySeq;
	const img = new Image();
	img.onload = () => {
		if (seq !== remoteGoalApplySeq) return;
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
		}
	};
	img.src = uri;
}

function smartMergeWithGoal(remoteImg) {
	const w = main_canvas.width;
	const h = main_canvas.height;

	const remoteCanvas = make_canvas(w, h);
	remoteCanvas.ctx.drawImage(remoteImg, 0, 0);

	const localImgData = main_ctx.getImageData(0, 0, w, h);
	const remoteData = remoteCanvas.ctx.getImageData(0, 0, w, h).data;
	const goalData = goal_ctx.getImageData(0, 0, Math.min(w, goal_canvas.width), Math.min(h, goal_canvas.height));
	const gw = goalData.width;
	const gh = goalData.height;
	const gPixels = goalData.data;
	const lPixels = localImgData.data;

	for (let y = 0; y < h; y++) {
		for (let x = 0; x < w; x++) {
			const i = (y * w + x) * 4;
			if (x >= gw || y >= gh) continue;
			const gi = (y * gw + x) * 4;

			const gr = gPixels[gi], gg = gPixels[gi + 1], gb = gPixels[gi + 2];

			const dLocal =
				(lPixels[i] - gr) ** 2 +
				(lPixels[i + 1] - gg) ** 2 +
				(lPixels[i + 2] - gb) ** 2;

			const dRemote =
				(remoteData[i] - gr) ** 2 +
				(remoteData[i + 1] - gg) ** 2 +
				(remoteData[i + 2] - gb) ** 2;

			if (dRemote < dLocal) {
				lPixels[i] = remoteData[i];
				lPixels[i + 1] = remoteData[i + 1];
				lPixels[i + 2] = remoteData[i + 2];
				lPixels[i + 3] = remoteData[i + 3];
			}
		}
	}

	isApplyingRemoteCanvas = true;
	try {
		undoable({
			name: "Co-op Smart Merge",
			icon: get_help_folder_icon("p_database.png"),
		}, () => {
			main_ctx.putImageData(localImgData, 0, 0);
		});
		captureSnapshot();
		calculate_similarity?.();
	} finally {
		isApplyingRemoteCanvas = false;
	}

	// Рассылаем объединённый результат всей комнате
	broadcastFullCanvas();
}

function showConflictDialog(remoteName, remoteSim, localSim, remoteCanvasUri, remoteGoalUri, remoteCustomGoal = false) {
	const $w = $DialogWindow();
	$w.title("Co-op Sync Conflict");
	const remoteWins = remoteSim >= localSim;

	$w.$main.append(`
		<p>Оба игрока уже начали рисовать.</p>
		<p>
			<b>Твой прогресс:</b> ${localSim.toFixed(1)}%<br>
			<b>В комнате (${remoteName}):</b> ${remoteSim.toFixed(1)}%
		</p>
		<p>Как синхронизировать холст?</p>
	`);

	const $btnRemote = $w.$Button(
		`Взять рисунок комнаты (${remoteSim.toFixed(1)}%)${remoteWins ? " ★" : ""}`,
		() => {
			if (remoteGoalUri) applyRemoteGoal(remoteGoalUri, remoteCustomGoal);
			queueOrApplyRemotePatch(remoteCanvasUri, 0, 0, true);
			$w.close();
		}
	);

	$w.$Button("Склеить лучшее по референсу (Smart Merge)", () => {
		if (remoteGoalUri) applyRemoteGoal(remoteGoalUri, remoteCustomGoal);
		const img = new Image();
		img.onload = () => smartMergeWithGoal(img);
		img.src = remoteCanvasUri;
		$w.close();
	});

	const $btnLocal = $w.$Button(
		`Перезаписать комнату своим (${localSim.toFixed(1)}%)${!remoteWins ? " ★" : ""}`,
		() => {
			localStateAuthoritative = true;
			broadcastGoal();
			broadcastFullCanvas();
			$w.close();
		}
	);

	$w.center();
	(remoteWins ? $btnRemote : $btnLocal).focus();
}

// --- Курсоры напарников ---

function ensurePeer(id, name, color) {
	let peer = peers.get(id);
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
		peer = { name, color, $cursor: $wrapper, lastSeen: Date.now() };
		peers.set(id, peer);
		updateStatusBadge();
	}
	peer.lastSeen = Date.now();
	return peer;
}

function updatePeerCursor(id, name, color, x, y, away) {
	const peer = ensurePeer(id, name, color);
	if (away) {
		peer.$cursor.hide();
		return;
	}
	const rect = window.canvas_bounding_client_rect;
	if (!rect) return;
	peer.$cursor.css({
		display: "block",
		left: rect.left + magnification * x,
		top: rect.top + magnification * y,
	});
}

// --- Обработка входящих сообщений ---

function handleCoopPayload(fromId, senderName, payload) {
	ensurePeer(fromId, senderName, payload.color);

	switch (payload.type) {
		case "hello": {
			// Новый участник зашёл — отвечаем ему своим состоянием
			const blank = isCanvasBlank(main_canvas);
			const customGoal = Boolean(window.goal_is_custom);
			sendCoopMessage({
				type: "state_offer",
				targetId: fromId,
				color: myColor,
				similarity: getCurrentSimilarity(),
				blank,
				customGoal,
				canvas: blank ? null : main_canvas.toDataURL("image/png"),
				goal: customGoal ? goal_canvas.toDataURL("image/png") : null,
			}, `state_offer:${fromId}`);
			break;
		}
		case "state_offer": {
			if (payload.targetId && payload.targetId !== peerId) return;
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
					queueOrApplyRemotePatch(payload.canvas, 0, 0, true);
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
				// Рисовали оба — показываем выбор (или приоритет по %)
				initialSyncDone = true;
				showConflictDialog(senderName, payload.similarity || 0, localSim, payload.canvas, payload.goal, remoteCustomGoal);
			}
			break;
		}
		case "patch": {
			queueOrApplyRemotePatch(payload.data, payload.x, payload.y, payload.full);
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
	if (isApplyingRemoteCanvas || !apClient || !roomTag) return;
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
		remoteGoalApplySeq++;
		pendingRemotePatches.length = 0;
		captureSnapshot();
		broadcastGoal();
		broadcastFullCanvas();
	});

	$G.on("session-restored.coop", () => {
		captureSnapshot();
	});

	$G.on("pointerup.coop", () => {
		setTimeout(flushPendingRemotePatches, 0);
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

	// Представляемся комнате после небольшой задержки, чтобы тег успел примениться на сервере AP
	helloTimer = setTimeout(() => {
		helloTimer = null;
		sendCoopMessage({ type: "hello", color: myColor });
	}, 400);
}

function sendBye() {
	sendCoopMessage({ type: "bye" });
}

export function cleanupCoop() {
	if (helloTimer) {
		clearTimeout(helloTimer);
		helloTimer = null;
	}
	if (sendQueueTimer) {
		clearTimeout(sendQueueTimer);
		sendQueueTimer = null;
	}
	sendQueue = [];
	if (apClient && roomTag) {
		sendBye();
		apClient.socket.off("bounced", handleBouncePacket);
	}
	sendDirtyPatchSoon.cancel();
	$G.off(".coop");
	$canvas.off(".coop");
	window.removeEventListener("beforeunload", sendBye);

	for (const peer of peers.values()) {
		peer.$cursor.remove();
	}
	peers.clear();
	chunkBuffers.clear();
	pendingRemotePatches.length = 0;

	$statusCoop?.remove();
	$statusCoop = null;
	apClient = null;
	roomTag = null;
	roomCode = "";
	isApplyingRemoteCanvas = false;
	isApplyingRemoteGoal = false;
	initialSyncDone = false;
	localStateAuthoritative = false;
	remoteGoalApplySeq++;
}
