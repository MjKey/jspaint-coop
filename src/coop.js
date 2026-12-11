// src/coop.js
/* global $app, $canvas, $goal_image, $status_area, $status_similarity, goal_canvas, goal_ctx, magnification, main_canvas, main_ctx */
import { $DialogWindow } from "./$ToolWindow.js";
import { calculate_similarity, undoable } from "./functions.js";
import { $G, debounce, get_help_folder_icon, make_canvas, to_canvas_coords } from "./helpers.js";

const CHUNK_SIZE = 24000; // безопасный размер чанка для AP WebSocket
const CURSOR_THROTTLE_MS = 80;

const peerId = `${Date.now().toString(36)}-${Math.random().toString(36).slice(2, 8)}`;
const myColor = `hsl(${Math.floor(Math.random() * 360)}, 75%, 50%)`;

const cursorImage = new Image();
cursorImage.src = "images/cursors/default.png";

let apClient = null;
let roomTag = null;
let roomCode = "";
let isApplyingRemote = false;
let prevSnapshotCanvas = null;
let $statusCoop = null;
let cursorLastSent = 0;

const peers = new Map(); // peerId -> { name, color, $cursor, lastSeen }
const chunkBuffers = new Map(); // msgId -> { parts: [], received: 0, total: 0 }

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

function computeDirtyRect() {
	const w = main_canvas.width;
	const h = main_canvas.height;
	if (!prevSnapshotCanvas || prevSnapshotCanvas.width !== w || prevSnapshotCanvas.height !== h) {
		return { x: 0, y: 0, w, h, full: true };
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
	const isMostlyFull = (rw * rh) > (w * h * 0.6);
	return isMostlyFull
		? { x: 0, y: 0, w, h, full: true }
		: { x: minX, y: minY, w: rw, h: rh, full: false };
}

function encodeRegion(x, y, w, h) {
	const tmp = make_canvas(w, h);
	tmp.ctx.drawImage(main_canvas, x, y, w, h, 0, 0, w, h);
	return tmp.toDataURL("image/png");
}

function updateStatusBadge() {
	if (!$statusCoop) return;
	const count = peers.size + 1;
	$statusCoop.text(`Co-op [${roomCode}]: ${count}`);
}

// --- Транспорт поверх AP Bounce (с чанкингом) ---

function sendCoopMessage(payload) {
	if (!apClient || !roomTag) return;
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
		apClient.bounce({ tags: [roomTag] }, {
			coop: true,
			peerId,
			sender: apClient.name,
			chunk: { msgId, idx, total, data: chunk },
		});
	}
}

function handleBouncePacket(packet, data) {
	if (!roomTag || !packet?.tags?.includes(roomTag)) return;
	if (!data?.coop || data.peerId === peerId) return;

	if (data.chunk) {
		const { msgId, idx, total, data: chunkStr } = data.chunk;
		let entry = chunkBuffers.get(msgId);
		if (!entry) {
			entry = { parts: new Array(total), received: 0, total };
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

function applyRemoteImage(uri, x = 0, y = 0, isFull = false) {
	const img = new Image();
	img.onload = () => {
		isApplyingRemote = true;
		undoable({
			name: "Co-op Sync",
			icon: get_help_folder_icon("p_database.png"),
		}, () => {
			if (isFull) {
				main_ctx.clearRect(0, 0, main_canvas.width, main_canvas.height);
			}
			main_ctx.drawImage(img, x, y);
		});
		captureSnapshot();
		calculate_similarity?.();
		isApplyingRemote = false;
	};
	img.src = uri;
}

function applyRemoteGoal(uri) {
	if (!uri) return;
	isApplyingRemote = true;
	$goal_image.attr("src", uri);
	// goal_canvas обновится через $goal_image.onload в app.js
	setTimeout(() => {
		isApplyingRemote = false;
	}, 200);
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

	isApplyingRemote = true;
	undoable({
		name: "Co-op Smart Merge",
		icon: get_help_folder_icon("p_database.png"),
	}, () => {
		main_ctx.putImageData(localImgData, 0, 0);
	});
	captureSnapshot();
	calculate_similarity?.();
	isApplyingRemote = false;

	// Рассылаем объединённый результат всей комнате
	broadcastFullCanvas();
}

function showConflictDialog(remoteName, remoteSim, localSim, remoteCanvasUri, remoteGoalUri) {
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
			if (remoteGoalUri) applyRemoteGoal(remoteGoalUri);
			applyRemoteImage(remoteCanvasUri, 0, 0, true);
			$w.close();
		}
	);

	$w.$Button("Склеить лучшее по референсу (Smart Merge)", () => {
		if (remoteGoalUri) applyRemoteGoal(remoteGoalUri);
		const img = new Image();
		img.onload = () => smartMergeWithGoal(img);
		img.src = remoteCanvasUri;
		$w.close();
	});

	const $btnLocal = $w.$Button(
		`Перезаписать комнату своим (${localSim.toFixed(1)}%)${!remoteWins ? " ★" : ""}`,
		() => {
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
			sendCoopMessage({
				type: "state_offer",
				targetId: fromId,
				color: myColor,
				similarity: getCurrentSimilarity(),
				blank: isCanvasBlank(main_canvas),
				canvas: main_canvas.toDataURL("image/png"),
				goal: goal_canvas.toDataURL("image/png"),
			});
			break;
		}
		case "state_offer": {
			if (payload.targetId && payload.targetId !== peerId) return;
			const localBlank = isCanvasBlank(main_canvas);
			const localSim = getCurrentSimilarity();

			if (payload.blank && !localBlank) {
				// У напарника пусто, у нас есть рисунок — отдаём наш
				broadcastGoal();
				broadcastFullCanvas();
			} else if (!payload.blank && localBlank) {
				// У нас пусто, у напарника есть рисунок — молча берём его
				if (payload.goal) applyRemoteGoal(payload.goal);
				applyRemoteImage(payload.canvas, 0, 0, true);
			} else if (!payload.blank && !localBlank) {
				// Рисовали оба — показываем выбор (или приоритет по %)
				showConflictDialog(senderName, payload.similarity || 0, localSim, payload.canvas, payload.goal);
			}
			break;
		}
		case "patch": {
			applyRemoteImage(payload.data, payload.x, payload.y, payload.full);
			break;
		}
		case "goal": {
			applyRemoteGoal(payload.data);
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
	});
}

function broadcastGoal() {
	sendCoopMessage({
		type: "goal",
		data: goal_canvas.toDataURL("image/png"),
	});
}

const sendDirtyPatchSoon = debounce(() => {
	if (isApplyingRemote || !apClient || !roomTag) return;
	const rect = computeDirtyRect();
	if (!rect) return;
	const data = encodeRegion(rect.x, rect.y, rect.w, rect.h);
	captureSnapshot();
	sendCoopMessage({
		type: "patch",
		x: rect.x,
		y: rect.y,
		full: rect.full,
		data,
	});
}, 120);

// --- Публичный API ---

export function initCoop(client, rawRoomCode) {
	cleanupCoop();

	const cleanCode = (rawRoomCode || "").trim();
	if (!cleanCode) return;

	apClient = client;
	roomCode = cleanCode;
	roomTag = `CoopPaint_${cleanCode}`;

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
		if (!isApplyingRemote) {
			sendDirtyPatchSoon();
		}
	});

	$G.on("save-goal.coop", () => {
		if (!isApplyingRemote) {
			broadcastGoal();
		}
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
	setTimeout(() => {
		sendCoopMessage({ type: "hello", color: myColor });
	}, 400);
}

function sendBye() {
	sendCoopMessage({ type: "bye" });
}

export function cleanupCoop() {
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

	$statusCoop?.remove();
	$statusCoop = null;
	apClient = null;
	roomTag = null;
	roomCode = "";
}
