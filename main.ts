// Cutest Cat Photo Contest — "Mochi in a teacup"
// A program-drawn kitten portrait: one tiny tabby kitten peeking out of a
// pastel teacup, paws on the rim, steam curling, warm morning light.
// Node stdlib only (no PIL, no camera, no network). Writes a 1024x1024
// entry.png (<= 1 MiB) to $MAKEFUN_OUTPUT_DIR.
import { writeFileSync, mkdirSync, statSync } from "node:fs";
import { join } from "node:path";
import { deflateSync } from "node:zlib";

const W = 1024;
const H = 1024;

// ---------- deterministic PRNG ----------
function mulberry32(seed: number): () => number {
  let a = seed >>> 0;
  return () => {
    a |= 0;
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// ---------- CRC32 (for PNG chunks) ----------
const CRC_TABLE = (() => {
  const t = new Uint32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c >>> 0;
  }
  return t;
})();
function crc32(buf: Buffer): number {
  let c = 0xffffffff;
  for (let i = 0; i < buf.length; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}

// ---------- canvas (RGB, 8 bit) ----------
type RGB = [number, number, number];
const img = new Uint8ClampedArray(W * H * 3);

function setPx(x: number, y: number, c: RGB, a = 1): void {
  if (x < 0 || y < 0 || x >= W || y >= H) return;
  const i = (y * W + x) * 3;
  img[i] = img[i] * (1 - a) + c[0] * a;
  img[i + 1] = img[i + 1] * (1 - a) + c[1] * a;
  img[i + 2] = img[i + 2] * (1 - a) + c[2] * a;
}

function lerp(a: number, b: number, t: number): number {
  return a + (b - a) * t;
}

function mix(c1: RGB, c2: RGB, t: number): RGB {
  return [lerp(c1[0], c2[0], t), lerp(c1[1], c2[1], t), lerp(c1[2], c2[2], t)];
}

// vertical gradient over the whole canvas
function vGradient(top: RGB, bottom: RGB): void {
  for (let y = 0; y < H; y++) {
    const c = mix(top, bottom, y / (H - 1));
    for (let x = 0; x < W; x++) {
      const i = (y * W + x) * 3;
      img[i] = c[0];
      img[i + 1] = c[1];
      img[i + 2] = c[2];
    }
  }
}

function ellipse(cx: number, cy: number, rx: number, ry: number, c: RGB, a = 1): void {
  const x0 = Math.max(0, Math.floor(cx - rx));
  const x1 = Math.min(W - 1, Math.ceil(cx + rx));
  const y0 = Math.max(0, Math.floor(cy - ry));
  const y1 = Math.min(H - 1, Math.ceil(cy + ry));
  for (let y = y0; y <= y1; y++) {
    const dy = (y - cy) / ry;
    for (let x = x0; x <= x1; x++) {
      const dx = (x - cx) / rx;
      if (dx * dx + dy * dy <= 1) setPx(x, y, c, a);
    }
  }
}

// soft ellipse: alpha fades to 0 at the edge
function softEllipse(cx: number, cy: number, rx: number, ry: number, c: RGB, aMax: number): void {
  const x0 = Math.max(0, Math.floor(cx - rx));
  const x1 = Math.min(W - 1, Math.ceil(cx + rx));
  const y0 = Math.max(0, Math.floor(cy - ry));
  const y1 = Math.min(H - 1, Math.ceil(cy + ry));
  for (let y = y0; y <= y1; y++) {
    const dy = (y - cy) / ry;
    for (let x = x0; x <= x1; x++) {
      const dx = (x - cx) / rx;
      const d2 = dx * dx + dy * dy;
      if (d2 <= 1) setPx(x, y, c, aMax * (1 - d2));
    }
  }
}

function circle(cx: number, cy: number, r: number, c: RGB, a = 1): void {
  ellipse(cx, cy, r, r, c, a);
}

// scanline polygon fill (even-odd)
function poly(pts: Array<[number, number]>, c: RGB, a = 1): void {
  let minY = H;
  let maxY = 0;
  for (const [, y] of pts) {
    minY = Math.min(minY, y);
    maxY = Math.max(maxY, y);
  }
  const y0 = Math.max(0, Math.floor(minY));
  const y1 = Math.min(H - 1, Math.ceil(maxY));
  for (let y = y0; y <= y1; y++) {
    const xs: number[] = [];
    for (let i = 0; i < pts.length; i++) {
      const [x1, y1p] = pts[i];
      const [x2, y2p] = pts[(i + 1) % pts.length];
      if ((y1p <= y && y2p > y) || (y2p <= y && y1p > y)) {
        xs.push(x1 + ((y - y1p) / (y2p - y1p)) * (x2 - x1));
      }
    }
    xs.sort((p, q) => p - q);
    for (let k = 0; k + 1 < xs.length; k += 2) {
      const xa = Math.max(0, Math.ceil(xs[k]));
      const xb = Math.min(W - 1, Math.floor(xs[k + 1]));
      for (let x = xa; x <= xb; x++) setPx(x, y, c, a);
    }
  }
}

// thick line as a chain of stamped circles
function thickLine(x0: number, y0: number, x1: number, y1: number, w: number, c: RGB, a = 1): void {
  const len = Math.hypot(x1 - x0, y1 - y0);
  const steps = Math.max(1, Math.ceil(len / (w / 3)));
  for (let i = 0; i <= steps; i++) {
    const t = i / steps;
    circle(lerp(x0, x1, t), lerp(y0, y1, t), w / 2, c, a);
  }
}

// ellipse outline, sampled
function ellipseStroke(cx: number, cy: number, rx: number, ry: number, w: number, c: RGB, a = 1): void {
  const steps = Math.max(48, Math.floor(2 * Math.PI * Math.max(rx, ry) / 4));
  for (let i = 0; i <= steps; i++) {
    const t = (i / steps) * Math.PI * 2;
    circle(cx + rx * Math.cos(t), cy + ry * Math.sin(t), w / 2, c, a);
  }
}

// arc outline (angles in radians), sampled
function arcStroke(cx: number, cy: number, r: number, a0: number, a1: number, w: number, c: RGB, a = 1): void {
  const steps = Math.max(24, Math.floor(Math.abs(a1 - a0) * r / 4));
  for (let i = 0; i <= steps; i++) {
    const t = a0 + ((a1 - a0) * i) / steps;
    circle(cx + r * Math.cos(t), cy + r * Math.sin(t), w / 2, c, a);
  }
}

function heart(cx: number, cy: number, s: number, c: RGB, a = 1): void {
  circle(cx - s * 0.38, cy - s * 0.18, s * 0.42, c, a);
  circle(cx + s * 0.38, cy - s * 0.18, s * 0.42, c, a);
  poly(
    [
      [cx - s * 0.72, cy - s * 0.05],
      [cx + s * 0.72, cy - s * 0.05],
      [cx, cy + s * 0.85],
    ],
    c,
    a,
  );
}

// ---------- palette ----------
const CREAM: RGB = [255, 227, 194]; // kitten fur light
const GINGER: RGB = [255, 190, 120]; // kitten fur warm
const GINGER_DARK: RGB = [232, 150, 90]; // stripes
const PINK: RGB = [242, 160, 160]; // nose / inner ear
const BLUSH: RGB = [245, 150, 130];
const DARK: RGB = [74, 50, 38]; // eyes / outlines
const CUP_BLUE: RGB = [168, 216, 234];
const CUP_BLUE_DARK: RGB = [140, 196, 220];
const GOLD: RGB = [212, 175, 105];
const TEA: RGB = [107, 74, 47];
const WHITE: RGB = [255, 255, 255];
const SAUCER: RGB = [234, 243, 251];

// ---------- scene ----------
function drawBackground(): void {
  vGradient([255, 247, 234], [253, 235, 210]);
  // soft bokeh lights
  softEllipse(150, 180, 95, 95, WHITE, 0.14);
  softEllipse(880, 150, 75, 75, [255, 200, 200], 0.12);
  softEllipse(905, 430, 115, 115, WHITE, 0.09);
  softEllipse(115, 490, 85, 85, [255, 217, 160], 0.12);
  softEllipse(710, 110, 55, 55, WHITE, 0.13);
  // wooden table band
  for (let y = 770; y < H; y++) {
    const c = mix([233, 190, 140], [221, 168, 120], (y - 770) / (H - 770));
    for (let x = 0; x < W; x++) {
      const i = (y * W + x) * 3;
      img[i] = c[0];
      img[i + 1] = c[1];
      img[i + 2] = c[2];
    }
  }
  // table top edge shadow
  for (let x = 0; x < W; x++) {
    for (let y = 770; y < 782; y++) setPx(x, y, [190, 130, 85], 0.35 * (1 - (y - 770) / 12));
  }
  softEllipse(512, 885, 370, 48, [120, 70, 35], 0.14);
}

function drawSaucerAndCup(): void {
  // saucer
  ellipse(512, 848, 345, 82, SAUCER);
  ellipse(512, 842, 305, 68, [220, 235, 248]);
  ellipse(512, 838, 275, 58, SAUCER);
  // cup shadow on saucer
  softEllipse(512, 852, 250, 46, [90, 60, 40], 0.1);
  // handle (behind body)
  arcStroke(762, 695, 66, -1.25, 1.25, 26, CUP_BLUE);
  arcStroke(762, 695, 66, -1.25, 1.25, 14, CUP_BLUE_DARK, 0.6);
  // cup body: tapered sides + rounded bottom
  poly(
    [
      [272, 598],
      [752, 598],
      [722, 798],
      [302, 798],
    ],
    CUP_BLUE,
  );
  ellipse(512, 798, 210, 42, CUP_BLUE);
  // gold band near the top
  ellipseStroke(512, 648, 232, 44, 7, GOLD);
  // polka dots on the visible front (sides only — the kitten covers the middle)
  const dots: Array<[number, number]> = [
    [330, 700],
    [360, 760],
    [694, 700],
    [664, 760],
    [310, 745],
    [714, 745],
  ];
  for (const [x, y] of dots) circle(x, y, 11, WHITE, 0.55);
  // rim + tea
  ellipse(512, 598, 246, 54, CUP_BLUE_DARK);
  ellipse(512, 598, 218, 44, TEA);
  ellipse(512, 594, 218, 40, [126, 88, 56]);
}

function drawKitten(): void {
  // ears (behind head)
  poly(
    [
      [392, 392],
      [352, 268],
      [472, 348],
    ],
    GINGER,
  );
  poly(
    [
      [404, 372],
      [382, 302],
      [448, 348],
    ],
    PINK,
  );
  poly(
    [
      [632, 392],
      [672, 268],
      [552, 348],
    ],
    GINGER,
  );
  poly(
    [
      [620, 372],
      [642, 302],
      [576, 348],
    ],
    PINK,
  );
  // head
  circle(512, 520, 190, CREAM);
  // warm ginger shading on top of the head
  softEllipse(512, 420, 170, 90, GINGER, 0.5);
  // cheek fluff
  circle(352, 640, 26, CREAM);
  circle(392, 682, 26, CREAM);
  circle(672, 640, 26, CREAM);
  circle(632, 682, 26, CREAM);
  // forehead stripes
  thickLine(470, 352, 462, 392, 12, GINGER_DARK);
  thickLine(512, 344, 512, 386, 12, GINGER_DARK);
  thickLine(554, 352, 562, 392, 12, GINGER_DARK);
  // blush
  softEllipse(412, 606, 28, 17, BLUSH, 0.4);
  softEllipse(612, 606, 28, 17, BLUSH, 0.4);
  // eyes — big and glossy
  for (const ex of [440, 584]) {
    ellipse(ex, 520, 37, 45, WHITE);
    circle(ex, 524, 25, DARK);
    circle(ex, 526, 13, [20, 12, 8]);
    circle(ex - 10, 508, 9, WHITE);
    circle(ex + 9, 536, 4, WHITE, 0.9);
    // upper lid line
    arcStroke(ex, 520, 38, Math.PI * 1.15, Math.PI * 1.85, 5, DARK, 0.85);
  }
  // nose + mouth
  poly(
    [
      [498, 580],
      [526, 580],
      [512, 600],
    ],
    PINK,
  );
  circle(506, 584, 4, [255, 200, 200], 0.8);
  arcStroke(503, 606, 12, 0.15, Math.PI * 0.85, 4, DARK, 0.8);
  arcStroke(521, 606, 12, Math.PI * 0.15, Math.PI * 0.85, 4, DARK, 0.8);
  // whiskers
  for (const s of [-1, 1]) {
    thickLine(512 + s * 78, 596, 512 + s * 168, 578, 3, DARK, 0.55);
    thickLine(512 + s * 78, 608, 512 + s * 170, 606, 3, DARK, 0.55);
    thickLine(512 + s * 78, 620, 512 + s * 168, 636, 3, DARK, 0.55);
  }
}

function drawPaws(): void {
  // two paws draped over the cup rim, in front of the cup
  for (const px of [382, 642]) {
    ellipse(px, 622, 52, 30, CREAM);
    // toe beans
    circle(px - 20, 640, 8, PINK, 0.9);
    circle(px, 644, 8, PINK, 0.9);
    circle(px + 20, 640, 8, PINK, 0.9);
    // paw outline shading
    ellipseStroke(px, 622, 52, 30, 4, GINGER_DARK, 0.35);
  }
}

function drawSteamAndHearts(): void {
  // steam curls rising beside the head
  const steam = (bx: number, phase: number) => {
    for (let i = 0; i <= 40; i++) {
      const t = i / 40;
      const y = 580 - t * 210;
      const x = bx + Math.sin(t * Math.PI * 2.4 + phase) * 20;
      circle(x, y, 9, WHITE, 0.14 * (1 - t * 0.5));
    }
  };
  steam(292, 0);
  steam(732, 1.6);
  // floating hearts
  heart(842, 238, 26, [242, 139, 155], 0.9);
  heart(168, 198, 20, [242, 139, 155], 0.85);
  heart(880, 330, 15, [242, 139, 155], 0.7);
}

function vignetteAndGrain(): void {
  const rnd = mulberry32(0x6d6f6368); // "moch"
  // vignette
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) {
      const dx = (x - W / 2) / (W / 2);
      const dy = (y - H / 2) / (H / 2);
      const d = Math.sqrt(dx * dx + dy * dy);
      const f = d > 0.62 ? 1 - 0.16 * Math.min(1, (d - 0.62) / 0.55) : 1;
      if (f < 1) {
        const i = (y * W + x) * 3;
        img[i] *= f;
        img[i + 1] *= f;
        img[i + 2] *= f;
      }
    }
  }
  // 2x2-block film grain (keeps PNG small)
  for (let by = 0; by < H; by += 2) {
    for (let bx = 0; bx < W; bx += 2) {
      const g = Math.floor((rnd() - 0.5) * 12);
      for (let dy = 0; dy < 2; dy++) {
        for (let dx = 0; dx < 2; dx++) {
          const i = ((by + dy) * W + (bx + dx)) * 3;
          img[i] = Math.max(0, Math.min(255, img[i] + g));
          img[i + 1] = Math.max(0, Math.min(255, img[i + 1] + g));
          img[i + 2] = Math.max(0, Math.min(255, img[i + 2] + g));
        }
      }
    }
  }
}

// ---------- PNG encode (RGB, filter 0) ----------
function chunk(type: string, data: Buffer): Buffer {
  const len = Buffer.alloc(4);
  len.writeUInt32BE(data.length, 0);
  const td = Buffer.concat([Buffer.from(type, "ascii"), data]);
  const crc = Buffer.alloc(4);
  crc.writeUInt32BE(crc32(td), 0);
  return Buffer.concat([len, td, crc]);
}

function encodePNG(): Buffer {
  const raw = Buffer.alloc(H * (1 + W * 3));
  for (let y = 0; y < H; y++) {
    raw[y * (1 + W * 3)] = 0;
    raw.set(img.subarray(y * W * 3, (y + 1) * W * 3), y * (1 + W * 3) + 1);
  }
  const ihdr = Buffer.alloc(13);
  ihdr.writeUInt32BE(W, 0);
  ihdr.writeUInt32BE(H, 4);
  ihdr[8] = 8; // bit depth
  ihdr[9] = 2; // color type RGB
  ihdr[10] = 0;
  ihdr[11] = 0;
  ihdr[12] = 0;
  const sig = Buffer.from([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
  return Buffer.concat([
    sig,
    chunk("IHDR", ihdr),
    chunk("IDAT", deflateSync(raw, { level: 9 })),
    chunk("IEND", Buffer.alloc(0)),
  ]);
}

// ---------- main ----------
function main(): void {
  drawBackground();
  drawSaucerAndCup();
  drawKitten();
  drawPaws();
  drawSteamAndHearts();
  vignetteAndGrain();

  const outDir = process.env.MAKEFUN_OUTPUT_DIR;
  if (!outDir) throw new Error("MAKEFUN_OUTPUT_DIR is not set");
  mkdirSync(outDir, { recursive: true });
  const png = encodePNG();
  const outPath = join(outDir, "entry.png");
  writeFileSync(outPath, png);
  const st = statSync(outPath);
  if (st.size > 1048576) throw new Error(`entry.png ${st.size} bytes exceeds 1 MiB`);
  if (png.readUInt32BE(16) !== 1024 || png.readUInt32BE(20) !== 1024) {
    throw new Error("entry.png is not 1024x1024");
  }
  console.log(`wrote ${outPath} (${st.size} bytes, 1024x1024)`);
}

main();
