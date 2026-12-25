const canvas = document.getElementById("game");
const ctx = canvas.getContext("2d");
const minimap = document.getElementById("minimap");
const mctx = minimap.getContext("2d");
const brushPanel = document.getElementById("brushPanel");
const needle = document.getElementById("needle");
const lockQuery = window.matchMedia("(orientation: portrait) and (pointer: coarse) and (max-width: 1024px)");

const W = 120;
const H = 90;
const HEIGHT_PX = 20;
const CONTINUOUS = new Set(["raise", "lower", "sea", "river", "sand", "grass", "forest", "mountain", "flatten"]);
const BRUSH_WEAK = { 1: 1, 3: 0.62, 5: 0.42, 9: 0.26 };
const ROOFS = [[198, 74, 62], [70, 110, 182], [154, 96, 58], [128, 84, 172]];
const WALLS = [[246, 231, 201], [238, 220, 196], [226, 232, 238], [244, 214, 196]];

let tiles = [];
let cam = { x: W / 2, y: H / 2 };
let zoom = 0.9;
let yaw = Math.PI / 4;
let targetYaw = yaw;
let tool = "explore";
let brush = 3;
let night = false;
let darkness = 0;
let day = 1;
let dayTime = 0;
let population = 0;
let stats = { houses: 0, trees: 0, farms: 0, markets: 0, happy: 100 };
let viewW = window.innerWidth;
let viewH = window.innerHeight;
let hover = null;
let painting = false;
let paintCenter = null;
let strokeId = 0;
let smoke = [];
let birds = [];
let cloudTime = 0;
let minimapDirty = true;
let statsTimer = 0;
let seed = Math.random() * 1000;
let spaceDown = false;

function isLocked() {
  return lockQuery.matches;
}

function clamp(value, min, max) {
  return Math.max(min, Math.min(max, value));
}

function lerp(a, b, t) {
  return a + (b - a) * t;
}

function hash(x, y, s) {
  const n = Math.sin(x * 127.1 + y * 311.7 + (s || 0) * 74.7 + seed) * 43758.5453;
  return n - Math.floor(n);
}

function mixColor(a, b, t) {
  return [
    Math.round(lerp(a[0], b[0], t)),
    Math.round(lerp(a[1], b[1], t)),
    Math.round(lerp(a[2], b[2], t))
  ];
}

function cssColor(color, shade, alpha) {
  const s = shade === undefined ? 1 : shade;
  const a = alpha === undefined ? 1 : alpha;
  return "rgba(" + Math.round(clamp(color[0] * s, 0, 255)) + "," + Math.round(clamp(color[1] * s, 0, 255)) + "," + Math.round(clamp(color[2] * s, 0, 255)) + "," + a + ")";
}

function valueNoise(x, y) {
  const xi = Math.floor(x);
  const yi = Math.floor(y);
  const xf = x - xi;
  const yf = y - yi;
  const u = xf * xf * (3 - 2 * xf);
  const v = yf * yf * (3 - 2 * yf);
  const a = hash(xi, yi, 11);
  const b = hash(xi + 1, yi, 11);
  const c = hash(xi, yi + 1, 11);
  const d = hash(xi + 1, yi + 1, 11);
  return lerp(lerp(a, b, u), lerp(c, d, u), v);
}

function fbm(x, y, octaves) {
  let total = 0;
  let amp = 0.55;
  let freq = 1;
  let norm = 0;
  for (let i = 0; i < octaves; i++) {
    total += valueNoise(x * freq, y * freq) * amp;
    norm += amp;
    amp *= 0.5;
    freq *= 2.1;
  }
  return total / norm;
}

function tileAt(x, y) {
  if (x < 0 || y < 0 || x >= W || y >= H) return null;
  return tiles[y * W + x];
}

function topZ(tile) {
  if (tile.water) return 0.12;
  return Math.round(tile.h * 4) / 4;
}

function generateWorld() {
  seed = Math.random() * 1000;
  tiles = [];
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) {
      const nx = x / W;
      const ny = y / H;
      const plain = fbm(x * 0.035, y * 0.035, 4);
      let h = -2.6 + nx * 4.6 + (plain - 0.5) * 2.3;
      const mdx = (nx - 0.8) * 1.3;
      const mdy = (ny - 0.3) * 1.8;
      const mask = clamp(1 - Math.sqrt(mdx * mdx + mdy * mdy) * 1.55, 0, 1);
      const ridge = fbm(x * 0.06 + 40, y * 0.06, 4);
      h += Math.pow(mask, 1.65) * (8 + ridge * 4.6);
      const hdx = (nx - 0.58) * 1.7;
      const hdy = (ny - 0.76) * 2.1;
      const hillMask = clamp(1 - Math.sqrt(hdx * hdx + hdy * hdy) * 1.8, 0, 1);
      h += hillMask * hillMask * 2.6;
      h = clamp(h, -2.6, 12);
      const moisture = fbm(x * 0.05 + 90, y * 0.05, 3);
      let tree = 0;
      if (h > 0.5 && h < 4.1 && moisture > 0.56 && hash(x, y, 3) > 0.32) {
        tree = h > 2.6 ? 2 : 1;
      }
      tiles.push({
        h: h,
        water: h < 0.15 ? 1 : 0,
        sand: h >= 0.15 && h < 0.48,
        tree: tree,
        obj: null,
        variant: Math.floor(hash(x, y, 9) * 4),
        age: 0
      });
    }
  }
  carveRiver();
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) {
      const tile = tileAt(x, y);
      if (!tile.water && tile.h < 0.75) {
        const nearWater = [tileAt(x + 1, y), tileAt(x - 1, y), tileAt(x, y + 1), tileAt(x, y - 1)].some(function (n) {
          return n && n.water;
        });
        if (nearWater) tile.sand = true;
      }
    }
  }
  population = 0;
  day = 1;
  dayTime = 0;
  smoke = [];
  cam = { x: W / 2, y: H / 2 };
  minimapDirty = true;
  recalcStats();
}

function carveRiver() {
  let start = null;
  let best = 999;
  for (let y = 14; y < 42; y++) {
    for (let x = 66; x < 94; x++) {
      const tile = tileAt(x, y);
      const score = Math.abs(tile.h - 3.7) + hash(x, y, 21);
      if (score < best) {
        best = score;
        start = { x: x, y: y };
      }
    }
  }
  let current = start;
  const visited = new Set();
  for (let step = 0; step < 420; step++) {
    const tile = tileAt(current.x, current.y);
    if (!tile) break;
    visited.add(current.x + "," + current.y);
    tile.water = 2;
    tile.h = Math.min(tile.h, Math.max(0.04, 3.3 - step * 0.045));
    tile.tree = 0;
    tile.obj = null;
    tile.sand = false;
    if (current.x < 16) break;
    const options = [
      { x: current.x - 1, y: current.y },
      { x: current.x, y: current.y + 1 },
      { x: current.x, y: current.y - 1 },
      { x: current.x + 1, y: current.y }
    ].filter(function (p) {
      return tileAt(p.x, p.y) && !visited.has(p.x + "," + p.y);
    });
    if (!options.length) break;
    options.sort(function (a, b) {
      const ta = tileAt(a.x, a.y);
      const tb = tileAt(b.x, b.y);
      return (ta.h + hash(a.x, a.y, step) * 1.1 + (a.x > current.x ? 0.9 : 0)) - (tb.h + hash(b.x, b.y, step) * 1.1 + (b.x > current.x ? 0.9 : 0));
    });
    current = options[0];
    const next = tileAt(current.x, current.y);
    if (next.water === 1 && next.h < 0) break;
  }
}

function project(x, y, z) {
  const dx = x - cam.x;
  const dy = y - cam.y;
  const cos = Math.cos(yaw);
  const sin = Math.sin(yaw);
  const rx = dx * cos - dy * sin;
  const ry = dx * sin + dy * cos;
  return {
    x: viewW / 2 + rx * 45.25 * zoom,
    y: viewH / 2 + ry * 22.63 * zoom - (z || 0) * HEIGHT_PX * zoom,
    depth: ry
  };
}

function inverse(sx, sy, z) {
  const rx = (sx - viewW / 2) / (45.25 * zoom);
  const ry = (sy - viewH / 2 + (z || 0) * HEIGHT_PX * zoom) / (22.63 * zoom);
  const cos = Math.cos(yaw);
  const sin = Math.sin(yaw);
  return {
    x: cam.x + rx * cos + ry * sin,
    y: cam.y - rx * sin + ry * cos
  };
}

function pick(sx, sy) {
  let z = 1;
  let point = inverse(sx, sy, z);
  for (let i = 0; i < 4; i++) {
    const tile = tileAt(Math.floor(point.x), Math.floor(point.y));
    if (tile) z = topZ(tile);
    point = inverse(sx, sy, z);
  }
  return { x: Math.floor(point.x), y: Math.floor(point.y), wx: point.x, wy: point.y };
}

function tileColor(tile, x, y) {
  if (tile.water === 2) return [74, 172, 196];
  if (tile.water === 1) {
    const t = clamp((tile.h + 2.4) / 2.4, 0, 1);
    return mixColor([24, 92, 150], [74, 164, 196], t);
  }
  if (tile.sand && tile.h < 0.65) return [233, 206, 146];
  const stops = [
    [0.4, [106, 192, 92]],
    [1.6, [82, 176, 84]],
    [3, [96, 166, 88]],
    [4.2, [130, 142, 98]],
    [5, [140, 140, 142]],
    [6.5, [170, 170, 174]],
    [8, [207, 210, 216]],
    [8.8, [246, 248, 252]],
    [12, [255, 255, 255]]
  ];
  let color = stops[stops.length - 1][1];
  for (let i = 1; i < stops.length; i++) {
    if (tile.h <= stops[i][0]) {
      const t = clamp((tile.h - stops[i - 1][0]) / (stops[i][0] - stops[i - 1][0]), 0, 1);
      color = mixColor(stops[i - 1][1], stops[i][1], t);
      break;
    }
  }
  const variation = 0.96 + hash(x, y, 31) * 0.08;
  color = [color[0] * variation, color[1] * variation, color[2] * variation];
  if (tile.tree && tile.h < 4.2) {
    color = mixColor(color, [52, 128, 66], 0.35);
  }
  return color;
}

function drawPoly(points, fill, stroke) {
  ctx.beginPath();
  ctx.moveTo(points[0].x, points[0].y);
  for (let i = 1; i < points.length; i++) ctx.lineTo(points[i].x, points[i].y);
  ctx.closePath();
  if (fill) {
    ctx.fillStyle = fill;
    ctx.fill();
  }
  if (stroke) {
    ctx.strokeStyle = stroke;
    ctx.lineWidth = 1;
    ctx.stroke();
  }
}

function worldPoly(points, fill, stroke) {
  drawPoly(points.map(function (p) {
    return project(p[0], p[1], p[2]);
  }), fill, stroke);
}

function facing(nx, ny) {
  return nx * Math.sin(yaw) + ny * Math.cos(yaw) > 0.02;
}

function drawTerrain(x, y, tile, time) {
  const z = topZ(tile);
  const corners = [[x, y, z], [x + 1, y, z], [x + 1, y + 1, z], [x, y + 1, z]];
  const color = tileColor(tile, x, y);
  const edges = [
    { a: 0, b: 1, nx: 0, ny: -1, ox: x, oy: y - 1, shade: 0.56 },
    { a: 1, b: 2, nx: 1, ny: 0, ox: x + 1, oy: y, shade: 0.64 },
    { a: 2, b: 3, nx: 0, ny: 1, ox: x, oy: y + 1, shade: 0.45 },
    { a: 3, b: 0, nx: -1, ny: 0, ox: x - 1, oy: y, shade: 0.78 }
  ];
  if (!tile.water) {
    for (const edge of edges) {
      if (!facing(edge.nx, edge.ny)) continue;
      const neighbor = tileAt(edge.ox, edge.oy);
      const nz = neighbor ? topZ(neighbor) : -2.6;
      if (z <= nz + 0.01) continue;
      const a = corners[edge.a];
      const b = corners[edge.b];
      worldPoly([a, b, [b[0], b[1], nz], [a[0], a[1], nz]], cssColor(color, edge.shade));
      if (z > 4.6 && zoom > 0.55) {
        ctx.strokeStyle = "rgba(0,0,0,0.16)";
        ctx.lineWidth = 1;
        for (let level = 5; level < z; level += 2) {
          const p1 = project(a[0], a[1], level);
          const p2 = project(b[0], b[1], level);
          ctx.beginPath();
          ctx.moveTo(p1.x, p1.y);
          ctx.lineTo(p2.x, p2.y);
          ctx.stroke();
        }
      }
    }
  }
  worldPoly(corners, cssColor(color), "rgba(0,0,0,0.07)");
  if (tile.water) {
    if (hash(x, y, 41) > 0.45) {
      const offset = (time * 0.12 + hash(x, y, 42)) % 0.7;
      const p1 = project(x + 0.18 + offset * 0.4, y + 0.35 + hash(x, y, 43) * 0.3, z + 0.02);
      const p2 = project(x + 0.48 + offset * 0.4, y + 0.35 + hash(x, y, 43) * 0.3, z + 0.02);
      ctx.strokeStyle = "rgba(255,255,255,0.4)";
      ctx.lineWidth = Math.max(1, 1.6 * zoom);
      ctx.beginPath();
      ctx.moveTo(p1.x, p1.y);
      ctx.lineTo(p2.x, p2.y);
      ctx.stroke();
    }
    return;
  }
  if (zoom > 0.62 && tile.h < 8.6) {
    const size = Math.max(1.4, 2.4 * zoom);
    for (let i = 0; i < 4; i++) {
      const px = x + 0.14 + hash(x, y, 50 + i) * 0.72;
      const py = y + 0.14 + hash(x, y, 60 + i) * 0.72;
      const p = project(px, py, z + 0.02);
      ctx.fillStyle = tile.sand ? "rgba(160,120,70,0.35)" : tile.h > 4.4 ? "rgba(70,70,78,0.35)" : "rgba(35,110,45,0.4)";
      ctx.fillRect(p.x, p.y, size, size);
    }
  }
}

function shadow(x, y, z, radius) {
  const p = project(x + 0.56, y + 0.56, z + 0.03);
  ctx.beginPath();
  ctx.ellipse(p.x, p.y, radius * zoom, radius * 0.45 * zoom, 0, 0, Math.PI * 2);
  ctx.fillStyle = "rgba(0,0,0,0.2)";
  ctx.fill();
}

function drawBox(x, y, inset, z0, z1, color) {
  const x0 = x + inset;
  const x1 = x + 1 - inset;
  const y0 = y + inset;
  const y1 = y + 1 - inset;
  const faces = [
    { nx: 0, ny: -1, shade: 0.62, pts: [[x0, y0, z0], [x1, y0, z0], [x1, y0, z1], [x0, y0, z1]] },
    { nx: 1, ny: 0, shade: 0.78, pts: [[x1, y0, z0], [x1, y1, z0], [x1, y1, z1], [x1, y0, z1]] },
    { nx: 0, ny: 1, shade: 0.92, pts: [[x1, y1, z0], [x0, y1, z0], [x0, y1, z1], [x1, y1, z1]] },
    { nx: -1, ny: 0, shade: 0.7, pts: [[x0, y1, z0], [x0, y0, z0], [x0, y0, z1], [x0, y1, z1]] }
  ];
  for (const face of faces) {
    if (facing(face.nx, face.ny)) {
      worldPoly(face.pts, cssColor(color, face.shade), "rgba(0,0,0,0.14)");
    }
  }
  worldPoly([[x0, y0, z1], [x1, y0, z1], [x1, y1, z1], [x0, y1, z1]], cssColor(color, 1.06), "rgba(0,0,0,0.12)");
}

function drawRoof(x, y, inset, zWall, zRoof, color) {
  const x0 = x + inset;
  const x1 = x + 1 - inset;
  const y0 = y + inset;
  const y1 = y + 1 - inset;
  const ym = y + 0.5;
  if (facing(0, -1)) {
    worldPoly([[x0, y0, zWall], [x1, y0, zWall], [x1, ym, zRoof], [x0, ym, zRoof]], cssColor(color, 0.72), "rgba(0,0,0,0.16)");
  }
  if (facing(0, 1)) {
    worldPoly([[x1, y1, zWall], [x0, y1, zWall], [x0, ym, zRoof], [x1, ym, zRoof]], cssColor(color, 1), "rgba(0,0,0,0.16)");
  }
  if (facing(-1, 0)) {
    worldPoly([[x0, y1, zWall], [x0, y0, zWall], [x0, ym, zRoof]], cssColor(color, 0.82), "rgba(0,0,0,0.16)");
  }
  if (facing(1, 0)) {
    worldPoly([[x1, y0, zWall], [x1, y1, zWall], [x1, ym, zRoof]], cssColor(color, 0.9), "rgba(0,0,0,0.16)");
  }
  const p1 = project(x0, ym, zRoof);
  const p2 = project(x1, ym, zRoof);
  ctx.strokeStyle = "rgba(0,0,0,0.25)";
  ctx.lineWidth = Math.max(1, 2 * zoom);
  ctx.beginPath();
  ctx.moveTo(p1.x, p1.y);
  ctx.lineTo(p2.x, p2.y);
  ctx.stroke();
}

function drawTree(x, y, tile) {
  const z = topZ(tile);
  shadow(x, y, z, 15);
  const base = project(x + 0.5, y + 0.5, z);
  const scale = zoom * (0.9 + hash(x, y, 71) * 0.35);
  ctx.fillStyle = "#6b4632";
  ctx.fillRect(base.x - 2.5 * scale, base.y - 17 * scale, 5 * scale, 17 * scale);
  if (tile.tree === 2) {
    const layers = [[30, 18], [24, 34], [17, 49]];
    for (let i = 0; i < layers.length; i++) {
      const width = layers[i][0] * scale;
      const top = base.y - layers[i][1] * scale;
      ctx.beginPath();
      ctx.moveTo(base.x - width / 2, top + 18 * scale);
      ctx.lineTo(base.x, top);
      ctx.lineTo(base.x + width / 2, top + 18 * scale);
      ctx.closePath();
      ctx.fillStyle = ["#2f7d4f", "#35915c", "#3fa66a"][i];
      ctx.fill();
    }
    return;
  }
  const blobs = [
    [-11, -30, 15, "#2f8f57"],
    [11, -31, 16, "#35a064"],
    [0, -43, 19, "#45b56f"],
    [-4, -36, 13, "#55c47e"]
  ];
  for (const blob of blobs) {
    ctx.beginPath();
    ctx.ellipse(base.x + blob[0] * scale, base.y + blob[1] * scale, blob[2] * scale, blob[2] * 0.82 * scale, 0, 0, Math.PI * 2);
    ctx.fillStyle = blob[3];
    ctx.fill();
  }
}

function drawObject(x, y, tile) {
  const z = topZ(tile);
  if (tile.tree && !tile.obj) drawTree(x, y, tile);
  if (!tile.obj) return;
  if (tile.obj === "road") {
    const deckZ = tile.water ? 0.55 : z + 0.04;
    const inset = 0.04;
    worldPoly(
      [[x + inset, y + inset, deckZ], [x + 1 - inset, y + inset, deckZ], [x + 1 - inset, y + 1 - inset, deckZ], [x + inset, y + 1 - inset, deckZ]],
      tile.water ? "#9a6b43" : "#4b4f57",
      "rgba(0,0,0,0.18)"
    );
    if (tile.water) {
      const posts = [[x + 0.12, y + 0.12], [x + 0.88, y + 0.12], [x + 0.88, y + 0.88], [x + 0.12, y + 0.88]];
      ctx.strokeStyle = "#6f4a2e";
      ctx.lineWidth = Math.max(2, 4 * zoom);
      for (const post of posts) {
        const top = project(post[0], post[1], deckZ);
        const bottom = project(post[0], post[1], 0.05);
        ctx.beginPath();
        ctx.moveTo(top.x, top.y);
        ctx.lineTo(bottom.x, bottom.y);
        ctx.stroke();
      }
    }
    const center = project(x + 0.5, y + 0.5, deckZ + 0.02);
    const dirs = [[1, 0], [-1, 0], [0, 1], [0, -1]];
    ctx.strokeStyle = tile.water ? "rgba(255,235,200,0.75)" : "rgba(255,255,255,0.8)";
    ctx.lineWidth = Math.max(1, 2.4 * zoom);
    ctx.setLineDash([6 * zoom, 6 * zoom]);
    for (const dir of dirs) {
      const neighbor = tileAt(x + dir[0], y + dir[1]);
      if (neighbor && neighbor.obj === "road") {
        const edge = project(x + 0.5 + dir[0] * 0.5, y + 0.5 + dir[1] * 0.5, deckZ + 0.02);
        ctx.beginPath();
        ctx.moveTo(center.x, center.y);
        ctx.lineTo(edge.x, edge.y);
        ctx.stroke();
      }
    }
    ctx.setLineDash([]);
    return;
  }
  if (tile.obj === "farm") {
    worldPoly(
      [[x + 0.06, y + 0.06, z + 0.04], [x + 0.94, y + 0.06, z + 0.04], [x + 0.94, y + 0.94, z + 0.04], [x + 0.06, y + 0.94, z + 0.04]],
      "#7a5636",
      "rgba(0,0,0,0.16)"
    );
    const crop = tile.age % 4 === 3 ? "#e8c84a" : "#69b84e";
    for (let row = 0; row < 4; row++) {
      const yy = y + 0.2 + row * 0.2;
      const p1 = project(x + 0.1, yy, z + 0.06);
      const p2 = project(x + 0.9, yy, z + 0.06);
      ctx.strokeStyle = "rgba(60,38,22,0.55)";
      ctx.lineWidth = Math.max(1, 3 * zoom);
      ctx.beginPath();
      ctx.moveTo(p1.x, p1.y);
      ctx.lineTo(p2.x, p2.y);
      ctx.stroke();
      ctx.fillStyle = crop;
      for (let i = 0; i < 5; i++) {
        const p = project(x + 0.16 + i * 0.17, yy, z + 0.1);
        ctx.beginPath();
        ctx.ellipse(p.x, p.y, 3.4 * zoom, 4.6 * zoom, 0, 0, Math.PI * 2);
        ctx.fill();
      }
    }
    return;
  }
  shadow(x, y, z, tile.obj === "tower" ? 17 : 21);
  if (tile.obj === "house") {
    drawBox(x, y, 0.22, z, z + 1.3, WALLS[tile.variant]);
    drawRoof(x, y, 0.15, z + 1.3, z + 2.2, ROOFS[tile.variant]);
    if (facing(0, 1)) {
      worldPoly([[x + 0.44, y + 0.78, z], [x + 0.57, y + 0.78, z], [x + 0.57, y + 0.78, z + 0.68], [x + 0.44, y + 0.78, z + 0.68]], "#6b4632");
      worldPoly([[x + 0.28, y + 0.78, z + 0.72], [x + 0.4, y + 0.78, z + 0.72], [x + 0.4, y + 0.78, z + 1.02], [x + 0.28, y + 0.78, z + 1.02]], darkness > 0.4 ? "#ffd76a" : "#9fd4e8");
    }
    if (facing(1, 0)) {
      worldPoly([[x + 0.78, y + 0.38, z + 0.72], [x + 0.78, y + 0.54, z + 0.72], [x + 0.78, y + 0.54, z + 1.02], [x + 0.78, y + 0.38, z + 1.02]], darkness > 0.4 ? "#ffd76a" : "#9fd4e8");
    }
    return;
  }
  if (tile.obj === "market") {
    drawBox(x, y, 0.2, z, z + 0.8, [238, 220, 190]);
    drawRoof(x, y, 0.08, z + 0.8, z + 1.45, [214, 74, 66]);
    if (facing(0, 1)) {
      ctx.strokeStyle = "rgba(255,255,255,0.85)";
      ctx.lineWidth = Math.max(2, 5 * zoom);
      for (let i = 0; i < 4; i++) {
        const xx = x + 0.2 + i * 0.2;
        const p1 = project(xx, y + 0.92, z + 0.82);
        const p2 = project(xx, y + 0.5, z + 1.43);
        ctx.beginPath();
        ctx.moveTo(p1.x, p1.y);
        ctx.lineTo(p2.x, p2.y);
        ctx.stroke();
      }
    }
    return;
  }
  if (tile.obj === "tower") {
    drawBox(x, y, 0.3, z, z + 3.1, [168, 170, 176]);
    drawBox(x, y, 0.23, z + 3.1, z + 3.45, [150, 152, 160]);
    const apex = [x + 0.5, y + 0.5, z + 4.45];
    const baseCorners = [[x + 0.24, y + 0.24, z + 3.45], [x + 0.76, y + 0.24, z + 3.45], [x + 0.76, y + 0.76, z + 3.45], [x + 0.24, y + 0.76, z + 3.45]];
    const normals = [[0, -1], [1, 0], [0, 1], [-1, 0]];
    const shades = [0.65, 0.8, 1, 0.72];
    for (let i = 0; i < 4; i++) {
      if (facing(normals[i][0], normals[i][1])) {
        worldPoly([baseCorners[i], baseCorners[(i + 1) % 4], apex], cssColor([74, 96, 140], shades[i]), "rgba(0,0,0,0.16)");
      }
    }
    if (facing(0, 1)) {
      worldPoly([[x + 0.44, y + 0.7, z + 2.1], [x + 0.56, y + 0.7, z + 2.1], [x + 0.56, y + 0.7, z + 2.55], [x + 0.44, y + 0.7, z + 2.55]], darkness > 0.4 ? "#ffd76a" : "#334155");
    }
  }
}

function falloff(dist) {
  if (brush === 1) return 1;
  const radius = (brush - 1) / 2;
  const n = clamp(dist / (radius + 0.55), 0, 1);
  return (Math.cos(Math.PI * n) + 1) / 2;
}

function forBrush(cx, cy, fn) {
  const radius = Math.floor(brush / 2);
  for (let y = cy - radius; y <= cy + radius; y++) {
    for (let x = cx - radius; x <= cx + radius; x++) {
      const tile = tileAt(x, y);
      if (!tile) continue;
      const dist = Math.sqrt((x - cx) * (x - cx) + (y - cy) * (y - cy));
      if (dist > radius + 0.45) continue;
      fn(x, y, tile, falloff(dist));
    }
  }
}

function cleanTile(tile) {
  tile.h = clamp(tile.h, -2.6, 12);
  if (tile.h < 0.15 && tile.water === 0) tile.water = 1;
  if (tile.h >= 0.15 && tile.water === 1) tile.water = 0;
  if (tile.water) {
    tile.tree = 0;
    if (tile.obj !== "road") tile.obj = null;
  }
  tile.sand = !tile.water && tile.h < 0.48;
  if (tile.h > 4.25) tile.tree = 0;
  if (tile.h > 4.8) tile.obj = null;
}

function applyContinuous(cx, cy, dt) {
  const weak = BRUSH_WEAK[brush];
  forBrush(cx, cy, function (x, y, tile, f) {
    if (f <= 0.01) return;
    const strength = weak * f;
    if (tool === "raise") {
      tile.h += 2.1 * dt * strength;
      if (tile.h > 0.3) tile.water = 0;
    } else if (tool === "lower") {
      tile.h -= 2.1 * dt * strength;
    } else if (tool === "mountain") {
      tile.h += 3 * dt * strength;
      if (tile.h > 0.3) tile.water = 0;
    } else if (tool === "sea") {
      tile.h += (-1.7 - tile.h) * Math.min(1, dt * 1.9 * strength);
      if (tile.h < 0.15) tile.water = 1;
    } else if (tool === "river") {
      tile.h += (0.04 - tile.h) * Math.min(1, dt * 2.3 * strength);
      if (tile.h < 0.38) tile.water = 2;
    } else if (tool === "sand") {
      tile.h += (0.34 - tile.h) * Math.min(1, dt * 2.2 * strength);
      if (tile.h > 0.15) tile.water = 0;
      tile.sand = true;
      tile.tree = 0;
    } else if (tool === "grass") {
      const target = clamp(tile.h, 0.55, 1.55);
      tile.h += (target - tile.h) * Math.min(1, dt * 2.1 * strength);
      tile.water = 0;
      tile.sand = false;
      if (hash(x, y, strokeId) < f * dt * 2) tile.tree = 0;
    } else if (tool === "forest") {
      const target = clamp(tile.h, 0.6, 2.3);
      tile.h += (target - tile.h) * Math.min(1, dt * 1.4 * strength);
      tile.water = 0;
      tile.sand = false;
      if (!tile.obj && tile.h > 0.5 && tile.h < 4.1 && Math.random() < f * dt * 2.6) {
        tile.tree = tile.h > 2.6 ? 2 : 1;
      }
    } else if (tool === "flatten") {
      const neighbors = [tileAt(x + 1, y), tileAt(x - 1, y), tileAt(x, y + 1), tileAt(x, y - 1)].filter(Boolean);
      const avg = neighbors.reduce(function (sum, n) { return sum + n.h; }, 0) / Math.max(1, neighbors.length);
      tile.h += (avg - tile.h) * Math.min(1, dt * 2.2 * strength);
    }
    cleanTile(tile);
    if (tool === "sand" && !tile.water) tile.sand = true;
    if ((tool === "grass" || tool === "forest") && tile.h >= 0.48) tile.sand = false;
  });
  minimapDirty = true;
}

function canBuild(tile) {
  return !tile.water && tile.h >= 0.35 && tile.h <= 4.4;
}

function applyDiscrete(cx, cy) {
  forBrush(cx, cy, function (x, y, tile, f) {
    const chance = brush === 1 || tool === "road" ? 1 : f;
    if (hash(x, y, strokeId * 13 + tool.length) > chance) return;
    if (tool === "road") {
      if (tile.h <= 4.7) {
        tile.obj = "road";
        tile.tree = 0;
      }
    } else if (tool === "house" || tool === "farm" || tool === "market" || tool === "tower") {
      if (canBuild(tile) && !tile.obj) {
        tile.obj = tool;
        tile.tree = 0;
        tile.variant = Math.floor(Math.random() * 4);
        tile.age = 0;
      }
    } else if (tool === "tree") {
      if (canBuild(tile) && !tile.obj) {
        tile.tree = tile.h > 2.6 ? 2 : 1;
      }
    } else if (tool === "erase") {
      tile.obj = null;
      tile.tree = 0;
    }
  });
  minimapDirty = true;
  recalcStats();
}

function recalcStats() {
  let houses = 0;
  let trees = 0;
  let farms = 0;
  let markets = 0;
  for (const tile of tiles) {
    if (tile.tree) trees++;
    if (tile.obj === "house") houses++;
    if (tile.obj === "farm") farms++;
    if (tile.obj === "market") markets++;
  }
  const happy = houses === 0 ? 100 : clamp(Math.round(58 + Math.min(22, trees * 0.04) + Math.min(14, farms * 2) + Math.min(12, markets * 4) - Math.max(0, houses - farms * 4 - markets * 6) * 0.7), 5, 100);
  stats = { houses: houses, trees: trees, farms: farms, markets: markets, happy: happy };
  document.getElementById("statPop").textContent = Math.floor(population);
  document.getElementById("statHouse").textContent = houses;
  document.getElementById("statTree").textContent = trees;
  document.getElementById("statDay").textContent = day;
  document.getElementById("statHappy").textContent = happy + "%";
}

function drawMinimap() {
  const temp = document.createElement("canvas");
  temp.width = W;
  temp.height = H;
  const tctx = temp.getContext("2d");
  const image = tctx.createImageData(W, H);
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) {
      const tile = tileAt(x, y);
      let color = tileColor(tile, x, y);
      if (tile.obj === "house") color = [255, 240, 220];
      if (tile.obj === "road") color = [70, 72, 80];
      if (tile.obj === "farm") color = [190, 170, 70];
      const i = (y * W + x) * 4;
      image.data[i] = color[0];
      image.data[i + 1] = color[1];
      image.data[i + 2] = color[2];
      image.data[i + 3] = 255;
    }
  }
  tctx.putImageData(image, 0, 0);
  mctx.clearRect(0, 0, minimap.width, minimap.height);
  mctx.imageSmoothingEnabled = false;
  mctx.drawImage(temp, 0, 0, minimap.width, minimap.height);
  const corners = [[0, 0], [viewW, 0], [viewW, viewH], [0, viewH]].map(function (p) {
    const world = inverse(p[0], p[1], 1);
    return {
      x: world.x / W * minimap.width,
      y: world.y / H * minimap.height
    };
  });
  mctx.beginPath();
  mctx.moveTo(corners[0].x, corners[0].y);
  for (let i = 1; i < corners.length; i++) mctx.lineTo(corners[i].x, corners[i].y);
  mctx.closePath();
  mctx.strokeStyle = "rgba(255,255,255,0.95)";
  mctx.lineWidth = 2;
  mctx.stroke();
}

function render(time) {
  const gradient = ctx.createLinearGradient(0, 0, 0, viewH);
  gradient.addColorStop(0, "#8fc7d9");
  gradient.addColorStop(1, "#5e9db5");
  ctx.fillStyle = gradient;
  ctx.fillRect(0, 0, viewW, viewH);
  const samples = [
    inverse(-260, -340, 0),
    inverse(viewW + 260, -340, 0),
    inverse(viewW + 260, viewH + 260, 0),
    inverse(-260, viewH + 260, 0),
    inverse(-260, -340, 12),
    inverse(viewW + 260, viewH + 260, 12)
  ];
  let minX = W;
  let maxX = 0;
  let minY = H;
  let maxY = 0;
  for (const sample of samples) {
    minX = Math.min(minX, Math.floor(sample.x) - 4);
    maxX = Math.max(maxX, Math.ceil(sample.x) + 4);
    minY = Math.min(minY, Math.floor(sample.y) - 4);
    maxY = Math.max(maxY, Math.ceil(sample.y) + 4);
  }
  minX = clamp(minX, 0, W - 1);
  maxX = clamp(maxX, 0, W - 1);
  minY = clamp(minY, 0, H - 1);
  maxY = clamp(maxY, 0, H - 1);
  const visible = [];
  const sin = Math.sin(yaw);
  const cos = Math.cos(yaw);
  for (let y = minY; y <= maxY; y++) {
    for (let x = minX; x <= maxX; x++) {
      visible.push({ x: x, y: y, depth: (x - cam.x) * sin + (y - cam.y) * cos });
    }
  }
  visible.sort(function (a, b) { return a.depth - b.depth; });
  for (const item of visible) {
    const tile = tileAt(item.x, item.y);
    drawTerrain(item.x, item.y, tile, time);
    drawObject(item.x, item.y, tile);
  }
  if (hover && tool !== "explore" && !isLocked()) {
    forBrush(hover.x, hover.y, function (x, y, tile, f) {
      const z = topZ(tile) + 0.07;
      worldPoly(
        [[x, y, z], [x + 1, y, z], [x + 1, y + 1, z], [x, y + 1, z]],
        "rgba(255,255,255," + (0.08 + f * 0.3) + ")",
        "rgba(255,255,255," + (0.35 + f * 0.55) + ")"
      );
    });
  }
  for (const puff of smoke) {
    ctx.beginPath();
    ctx.ellipse(puff.x, puff.y, puff.r, puff.r * 0.75, 0, 0, Math.PI * 2);
    ctx.fillStyle = "rgba(255,255,255," + puff.a + ")";
    ctx.fill();
  }
  ctx.fillStyle = "rgba(20,35,45,0.55)";
  for (const bird of birds) {
    const flap = Math.sin(time * 10 + bird.phase) * 3;
    ctx.beginPath();
    ctx.moveTo(bird.x - 7, bird.y + flap);
    ctx.quadraticCurveTo(bird.x, bird.y - 3, bird.x + 7, bird.y + flap);
    ctx.strokeStyle = "rgba(20,35,45,0.65)";
    ctx.lineWidth = 2;
    ctx.stroke();
  }
  for (let i = 0; i < 5; i++) {
    const cx = ((hash(i, 7, 99) * (viewW + 420) + cloudTime * (7 + i * 2)) % (viewW + 420)) - 210;
    const cy = hash(i, 13, 99) * viewH;
    ctx.beginPath();
    ctx.ellipse(cx, cy, 150, 42, -0.25, 0, Math.PI * 2);
    ctx.fillStyle = "rgba(20,45,35,0.08)";
    ctx.fill();
  }
  if (darkness > 0.01) {
    ctx.fillStyle = "rgba(4,8,34," + darkness * 0.42 + ")";
    ctx.fillRect(0, 0, viewW, viewH);
  }
}

function update(dt) {
  let diff = targetYaw - yaw;
  while (diff > Math.PI) diff -= Math.PI * 2;
  while (diff < -Math.PI) diff += Math.PI * 2;
  yaw += diff * Math.min(1, dt * 7);
  needle.style.transform = "rotate(" + (-(yaw - Math.PI / 4) * 180 / Math.PI) + "deg)";
  darkness += ((night ? 1 : 0) - darkness) * Math.min(1, dt * 3);
  cloudTime += dt;
  dayTime += dt;
  if (dayTime > 24) {
    dayTime = 0;
    day++;
    for (const tile of tiles) {
      if (tile.obj === "farm") tile.age++;
    }
    recalcStats();
  }
  const capacity = stats.houses * 6;
  const growth = 0.25 + stats.farms * 0.08 + stats.markets * 0.12;
  if (population < capacity) population = Math.min(capacity, population + dt * growth * Math.max(1, capacity * 0.03));
  if (population > capacity) population = Math.max(capacity, population - dt * 2);
  statsTimer += dt;
  if (statsTimer > 0.5) {
    statsTimer = 0;
    recalcStats();
    minimapDirty = true;
  }
  if (painting && paintCenter && CONTINUOUS.has(tool)) {
    applyContinuous(paintCenter.x, paintCenter.y, dt);
  }
  if (Math.random() < dt * 7) {
    for (let tries = 0; tries < 24; tries++) {
      const x = Math.floor(Math.random() * W);
      const y = Math.floor(Math.random() * H);
      const tile = tileAt(x, y);
      if (tile && tile.obj === "house") {
        const p = project(x + 0.68, y + 0.38, topZ(tile) + 2.25);
        smoke.push({ x: p.x, y: p.y, r: 3 * zoom, a: 0.42, life: 0 });
        break;
      }
    }
  }
  smoke = smoke.filter(function (puff) {
    puff.life += dt;
    puff.y -= dt * 17;
    puff.x += dt * 6;
    puff.r += dt * 6;
    puff.a -= dt * 0.16;
    return puff.a > 0;
  });
  if (Math.random() < dt * 0.14 && birds.length < 5) {
    birds.push({ x: -20, y: 60 + Math.random() * viewH * 0.35, speed: 42 + Math.random() * 35, phase: Math.random() * 9 });
  }
  birds = birds.filter(function (bird) {
    bird.x += bird.speed * dt;
    bird.y += Math.sin(cloudTime * 2 + bird.phase) * dt * 7;
    return bird.x < viewW + 30;
  });
  cam.x = clamp(cam.x, -8, W + 8);
  cam.y = clamp(cam.y, -8, H + 8);
}

function resize() {
  viewW = window.innerWidth;
  viewH = window.innerHeight;
  const dpr = Math.min(2, window.devicePixelRatio || 1);
  canvas.width = Math.floor(viewW * dpr);
  canvas.height = Math.floor(viewH * dpr);
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  minimapDirty = true;
}

function setTool(nextTool) {
  tool = nextTool;
  document.querySelectorAll("[data-tool]").forEach(function (button) {
    button.classList.toggle("active", button.dataset.tool === tool);
  });
  brushPanel.classList.toggle("show", tool !== "explore");
  canvas.classList.toggle("painting", tool !== "explore");
}

function setCategory(category) {
  document.querySelectorAll("[data-cat]").forEach(function (button) {
    button.classList.toggle("active", button.dataset.cat === category);
  });
  document.querySelectorAll("[data-group]").forEach(function (group) {
    group.classList.toggle("active", group.dataset.group === category);
  });
}

document.querySelectorAll("[data-cat]").forEach(function (button) {
  button.addEventListener("click", function () {
    setCategory(button.dataset.cat);
  });
});

document.querySelectorAll("[data-tool]").forEach(function (button) {
  button.addEventListener("click", function () {
    setTool(button.dataset.tool);
  });
});

document.querySelectorAll("[data-brush]").forEach(function (button) {
  button.addEventListener("click", function () {
    brush = Number(button.dataset.brush);
    document.querySelectorAll("[data-brush]").forEach(function (item) {
      item.classList.toggle("active", item === button);
    });
  });
});

function rotateStep(direction) {
  targetYaw += direction * Math.PI / 4;
}

document.getElementById("rotateLeft").addEventListener("click", function () { rotateStep(-1); });
document.getElementById("rotateRight").addEventListener("click", function () { rotateStep(1); });
document.getElementById("compass").addEventListener("click", function () {
  let diff = Math.PI / 4 - yaw;
  while (diff > Math.PI) diff -= Math.PI * 2;
  while (diff < -Math.PI) diff += Math.PI * 2;
  targetYaw = yaw + diff;
});
document.getElementById("zoomIn").addEventListener("click", function () {
  zoom = clamp(zoom * 1.22, 0.35, 2.3);
  minimapDirty = true;
});
document.getElementById("zoomOut").addEventListener("click", function () {
  zoom = clamp(zoom / 1.22, 0.35, 2.3);
  minimapDirty = true;
});
document.getElementById("nightToggle").addEventListener("click", function () {
  night = !night;
});
document.getElementById("closeHint").addEventListener("click", function () {
  document.getElementById("hint").style.display = "none";
});

let newWorldTimer = null;
document.getElementById("newWorld").addEventListener("click", function (event) {
  const button = event.currentTarget;
  if (!button.classList.contains("confirm")) {
    button.classList.add("confirm");
    button.textContent = "Yakin?";
    clearTimeout(newWorldTimer);
    newWorldTimer = setTimeout(function () {
      button.classList.remove("confirm");
      button.textContent = "Dunia Baru";
    }, 3000);
    return;
  }
  clearTimeout(newWorldTimer);
  button.classList.remove("confirm");
  button.textContent = "Dunia Baru";
  generateWorld();
});

window.addEventListener("keydown", function (event) {
  if (event.code === "Space") {
    spaceDown = true;
    event.preventDefault();
  }
  if (event.key === "q" || event.key === "Q") rotateStep(-1);
  if (event.key === "e" || event.key === "E") rotateStep(1);
});

window.addEventListener("keyup", function (event) {
  if (event.code === "Space") spaceDown = false;
});

const pointers = new Map();
let dragMode = null;
let lastPointer = null;
let lastTile = null;
let pinch = null;

function panBy(dx, dy) {
  const rx = dx / (45.25 * zoom);
  const ry = dy / (22.63 * zoom);
  const cos = Math.cos(yaw);
  const sin = Math.sin(yaw);
  cam.x -= rx * cos + ry * sin;
  cam.y -= -rx * sin + ry * cos;
  minimapDirty = true;
}

function paintLine(from, to) {
  const steps = Math.max(Math.abs(to.x - from.x), Math.abs(to.y - from.y), 1);
  for (let i = 1; i <= steps; i++) {
    const x = Math.round(lerp(from.x, to.x, i / steps));
    const y = Math.round(lerp(from.y, to.y, i / steps));
    applyDiscrete(x, y);
  }
}

canvas.addEventListener("contextmenu", function (event) {
  event.preventDefault();
});

canvas.addEventListener("pointerdown", function (event) {
  if (isLocked()) return;
  canvas.setPointerCapture(event.pointerId);
  pointers.set(event.pointerId, { x: event.clientX, y: event.clientY });
  if (pointers.size === 2) {
    const points = Array.from(pointers.values());
    pinch = {
      dist: Math.hypot(points[0].x - points[1].x, points[0].y - points[1].y),
      angle: Math.atan2(points[1].y - points[0].y, points[1].x - points[0].x),
      mid: { x: (points[0].x + points[1].x) / 2, y: (points[0].y + points[1].y) / 2 }
    };
    dragMode = "pinch";
    painting = false;
    return;
  }
  lastPointer = { x: event.clientX, y: event.clientY };
  if (event.shiftKey) {
    dragMode = "rotate";
    return;
  }
  if (tool === "explore" || spaceDown || event.button === 1 || event.button === 2) {
    dragMode = "pan";
    return;
  }
  dragMode = "paint";
  painting = true;
  strokeId++;
  const picked = pick(event.clientX, event.clientY);
  paintCenter = picked;
  lastTile = picked;
  hover = picked;
  if (!CONTINUOUS.has(tool)) applyDiscrete(picked.x, picked.y);
});

canvas.addEventListener("pointermove", function (event) {
  if (isLocked()) return;
  hover = pick(event.clientX, event.clientY);
  if (pointers.has(event.pointerId)) {
    pointers.set(event.pointerId, { x: event.clientX, y: event.clientY });
  }
  if (dragMode === "pinch" && pointers.size === 2 && pinch) {
    const points = Array.from(pointers.values());
    const dist = Math.hypot(points[0].x - points[1].x, points[0].y - points[1].y);
    const angle = Math.atan2(points[1].y - points[0].y, points[1].x - points[0].x);
    const mid = { x: (points[0].x + points[1].x) / 2, y: (points[0].y + points[1].y) / 2 };
    if (pinch.dist > 0) zoom = clamp(zoom * dist / pinch.dist, 0.35, 2.3);
    let angleDiff = angle - pinch.angle;
    while (angleDiff > Math.PI) angleDiff -= Math.PI * 2;
    while (angleDiff < -Math.PI) angleDiff += Math.PI * 2;
    yaw += angleDiff;
    targetYaw = yaw;
    panBy(mid.x - pinch.mid.x, mid.y - pinch.mid.y);
    pinch = { dist: dist, angle: angle, mid: mid };
    minimapDirty = true;
    return;
  }
  if (!lastPointer) return;
  const dx = event.clientX - lastPointer.x;
  const dy = event.clientY - lastPointer.y;
  lastPointer = { x: event.clientX, y: event.clientY };
  if (dragMode === "pan") {
    panBy(dx, dy);
  } else if (dragMode === "rotate") {
    yaw += dx * 0.006;
    targetYaw = yaw;
    minimapDirty = true;
  } else if (dragMode === "paint") {
    const picked = pick(event.clientX, event.clientY);
    paintCenter = picked;
    if (!CONTINUOUS.has(tool) && lastTile && (picked.x !== lastTile.x || picked.y !== lastTile.y)) {
      paintLine(lastTile, picked);
      lastTile = picked;
    }
  }
});

function endPointer(event) {
  pointers.delete(event.pointerId);
  if (pointers.size < 2) pinch = null;
  if (pointers.size === 0) {
    dragMode = null;
    painting = false;
    paintCenter = null;
    lastPointer = null;
    lastTile = null;
  }
}

canvas.addEventListener("pointerup", endPointer);
canvas.addEventListener("pointercancel", endPointer);
canvas.addEventListener("pointerleave", function () {
  hover = null;
});

canvas.addEventListener("wheel", function (event) {
  if (isLocked()) return;
  event.preventDefault();
  const before = inverse(event.clientX, event.clientY, 1);
  zoom = clamp(zoom * Math.exp(-event.deltaY * 0.0011), 0.35, 2.3);
  const after = inverse(event.clientX, event.clientY, 1);
  cam.x += before.x - after.x;
  cam.y += before.y - after.y;
  minimapDirty = true;
}, { passive: false });

let minimapDragging = false;
function minimapMove(event) {
  const rect = minimap.getBoundingClientRect();
  const x = (event.clientX - rect.left) / rect.width;
  const y = (event.clientY - rect.top) / rect.height;
  cam.x = clamp(x * W, 0, W);
  cam.y = clamp(y * H, 0, H);
  minimapDirty = true;
}

minimap.addEventListener("pointerdown", function (event) {
  if (isLocked()) return;
  minimapDragging = true;
  minimap.setPointerCapture(event.pointerId);
  minimapMove(event);
});

minimap.addEventListener("pointermove", function (event) {
  if (minimapDragging && !isLocked()) minimapMove(event);
});

minimap.addEventListener("pointerup", function () {
  minimapDragging = false;
});

window.addEventListener("resize", resize);
window.addEventListener("orientationchange", function () {
  setTimeout(resize, 80);
});

let lastTime = performance.now();
function loop(now) {
  const dt = Math.min(0.05, (now - lastTime) / 1000);
  lastTime = now;
  if (!isLocked()) {
    update(dt);
    render(now / 1000);
    if (minimapDirty) {
      drawMinimap();
      minimapDirty = false;
    }
  }
  requestAnimationFrame(loop);
}

resize();
zoom = window.innerWidth < 900 ? 0.72 : 0.92;
generateWorld();
setCategory("jelajah");
setTool("explore");
requestAnimationFrame(loop);
