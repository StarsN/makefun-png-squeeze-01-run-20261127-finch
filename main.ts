// png-squeeze-01-run-20261127 entry: squeeze 1280x720 RGBA screenshots into the
// smallest lossless PNG.
//
// Approach: decode each screenshot, reduce its colour form (palette when at most
// 256 colours, grey / grey+alpha / RGB when the pixels allow, a tRNS key when a
// single transparent value can stand for the alpha channel), choose each row's
// filter between unfiltered and the fewest-distinct-pairs heuristic by screening
// with zlib level 6, then compress the filtered bytes with a purpose-built
// optimal-parsing deflate (hash-chain LZ77, dynamic-programming parse, dynamic
// Huffman by package-merge, two cost-model iterations, fixed-size blocks), in the
// manner of zopfli. Deterministic: no clock, no randomness, no environment input
// beyond MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR.
//
// The PNG codec, filter and colour-form logic are adapted from the kit's own
// MIT-licensed png.mjs and scale.mjs (make.fun); the deflate is written from
// scratch for this entry. Node 22 built-ins only; no dependencies, no network.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync } from 'node:zlib';

// ---------------------------------------------------------------- PNG codec ----

const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function adler32(data) {
  let a = 1, b = 0;
  const MOD = 65521;
  let i = 0;
  while (i < data.length) {
    const end = Math.min(data.length, i + 5552);
    // Unrolled by 8: after byte k of the group, a has grown by d0+...+dk, so
    // b grows by 8*a + 8*d0 + 7*d1 + ... + 1*d7 over the group. Exact: all
    // values stay far below 2^53 and the block-end modulo is unchanged.
    let j = i;
    const end8 = end - 7;
    for (; j < end8; j += 8) {
      const d0 = data[j], d1 = data[j + 1], d2 = data[j + 2], d3 = data[j + 3];
      const d4 = data[j + 4], d5 = data[j + 5], d6 = data[j + 6], d7 = data[j + 7];
      b += 8 * a + 8 * d0 + 7 * d1 + 6 * d2 + 5 * d3 + 4 * d4 + 3 * d5 + 2 * d6 + d7;
      a += d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7;
    }
    for (; j < end; j++) { a += data[j]; b += a; }
    a %= MOD; b %= MOD;
    i = end;
  }
  return ((b << 16) | a) >>> 0;
}

const ascii = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));

function pngOf(chunks) {
  let size = SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

// Decode a PNG (bit depth 8, non-interlaced, colour types 0/2/3/4/6) to RGBA.
// Returns { ok: true, rgba, width, height } or { ok: false, why }.
function decodePng(bytes) {
  const fail = (why) => ({ ok: false, why });
  if (bytes.length < 8) return fail('short file');
  for (let i = 0; i < 8; i++) if (bytes[i] !== SIGNATURE[i]) return fail('bad signature');
  let at = 8;
  let width = 0, height = 0, colourType = -1, bitDepth = 0;
  let plte = null, trns = null;
  const idat = [];
  let seenIhdr = false, seenIend = false;
  while (at + 8 <= bytes.length) {
    const len = (bytes[at] << 24) | (bytes[at + 1] << 16) | (bytes[at + 2] << 8) | bytes[at + 3];
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const dataStart = at + 8;
    const dataEnd = dataStart + len;
    if (dataEnd + 4 > bytes.length) return fail('chunk overruns file');
    const crc = (bytes[dataEnd] << 24) | (bytes[dataEnd + 1] << 16) | (bytes[dataEnd + 2] << 8) | bytes[dataEnd + 3];
    if ((crc32(bytes, at + 4, dataEnd) >>> 0) !== (crc >>> 0)) return fail('bad CRC in ' + type);
    const data = bytes.subarray(dataStart, dataEnd);
    if (type === 'IHDR') {
      if (seenIhdr || at !== 8) return fail('IHDR misplaced');
      seenIhdr = true;
      width = (data[0] << 24) | (data[1] << 16) | (data[2] << 8) | data[3];
      height = (data[4] << 24) | (data[5] << 16) | (data[6] << 8) | data[7];
      bitDepth = data[8];
      colourType = data[9];
      if (bitDepth !== 8 || data[10] !== 0 || data[11] !== 0 || data[12] !== 0) return fail('unsupported IHDR');
      if (!(colourType in CHANNELS)) return fail('unsupported colour type ' + colourType);
    } else if (type === 'PLTE') {
      if (!seenIhdr || idat.length > 0 || plte !== null) return fail('PLTE misplaced');
      if (colourType !== 3 || len === 0 || len % 3 !== 0 || len > 768) return fail('bad PLTE');
      plte = data;
    } else if (type === 'tRNS') {
      if (!seenIhdr || idat.length > 0 || trns !== null) return fail('tRNS misplaced');
      if (colourType === 3) { if (len > (plte ? plte.length / 3 : 0)) return fail('bad tRNS'); }
      else if (colourType === 0) { if (len !== 2) return fail('bad tRNS'); }
      else if (colourType === 2) { if (len !== 6) return fail('bad tRNS'); }
      else return fail('tRNS with colour type ' + colourType);
      trns = data;
    } else if (type === 'IDAT') {
      if (!seenIhdr) return fail('IDAT before IHDR');
      idat.push(data);
    } else if (type === 'IEND') {
      if (len !== 0) return fail('bad IEND');
      seenIend = true;
      at = dataEnd + 4;
      break;
    } else {
      return fail('unexpected chunk ' + type);
    }
    at = dataEnd + 4;
  }
  if (!seenIhdr || !seenIend || idat.length === 0) return fail('missing chunk');
  if (colourType === 3 && plte === null) return fail('palette missing PLTE');
  const ch = CHANNELS[colourType];
  const stride = width * ch;
  let raw;
  try {
    const joined = new Uint8Array(idat.reduce((a, c) => a + c.length, 0));
    let off = 0;
    for (const c of idat) { joined.set(c, off); off += c.length; }
    raw = inflateSync(joined);
  } catch (e) {
    return fail('inflate failed');
  }
  if (raw.length !== height * (stride + 1)) return fail('wrong inflated size');
  // Unfilter into samples.
  const samples = new Uint8Array(height * stride);
  const paeth = (a, b, c) => {
    const p = a + b - c;
    const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
    return pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
  };
  for (let y = 0; y < height; y++) {
    const f = raw[y * (stride + 1)];
    const row = raw.subarray(y * (stride + 1) + 1, (y + 1) * (stride + 1));
    const out = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    if (f === 0) {
      out.set(row);
    } else if (f === 1) {
      for (let x = 0; x < stride; x++) out[x] = (row[x] + (x >= ch ? out[x - ch] : 0)) & 0xff;
    } else if (f === 2) {
      for (let x = 0; x < stride; x++) out[x] = (row[x] + (prev ? prev[x] : 0)) & 0xff;
    } else if (f === 3) {
      for (let x = 0; x < stride; x++) {
        const a = x >= ch ? out[x - ch] : 0;
        const b = prev ? prev[x] : 0;
        out[x] = (row[x] + ((a + b) >> 1)) & 0xff;
      }
    } else if (f === 4) {
      for (let x = 0; x < stride; x++) {
        const a = x >= ch ? out[x - ch] : 0;
        const b = prev ? prev[x] : 0;
        const c = x >= ch && prev ? prev[x - ch] : 0;
        out[x] = (row[x] + paeth(a, b, c)) & 0xff;
      }
    } else {
      return fail('bad filter ' + f);
    }
  }
  // Expand samples to RGBA.
  const rgba = new Uint8Array(width * height * 4);
  if (colourType === 6) {
    rgba.set(samples);
  } else if (colourType === 2) {
    for (let i = 0, s = 0, d = 0; i < width * height; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2]; rgba[d + 3] = 255;
    }
    if (trns) {
      const kr = (trns[0] << 8) | trns[1], kg = (trns[2] << 8) | trns[3], kb = (trns[4] << 8) | trns[5];
      for (let d = 0; d < rgba.length; d += 4) {
        if (rgba[d] === kr && rgba[d + 1] === kg && rgba[d + 2] === kb) rgba[d + 3] = 0;
      }
    }
  } else if (colourType === 0) {
    for (let i = 0, d = 0; i < width * height; i++, d += 4) {
      const g = samples[i];
      rgba[d] = g; rgba[d + 1] = g; rgba[d + 2] = g; rgba[d + 3] = 255;
    }
    if (trns) {
      const kg = (trns[0] << 8) | trns[1];
      for (let d = 0; d < rgba.length; d += 4) if (rgba[d] === kg) rgba[d + 3] = 0;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < width * height; i++, s += 2, d += 4) {
      const g = samples[s];
      rgba[d] = g; rgba[d + 1] = g; rgba[d + 2] = g; rgba[d + 3] = samples[s + 1];
    }
  } else if (colourType === 3) {
    for (let i = 0, d = 0; i < width * height; i++, d += 4) {
      const idx = samples[i];
      if (idx * 3 + 2 >= plte.length) return fail('palette index out of range');
      rgba[d] = plte[idx * 3]; rgba[d + 1] = plte[idx * 3 + 1]; rgba[d + 2] = plte[idx * 3 + 2];
      rgba[d + 3] = trns && idx < trns.length ? trns[idx] : 255;
    }
  }
  return { ok: true, rgba, width, height };
}

// One row filtered by type t (0 None, 1 Sub, 2 Up, 3 Average, 4 Paeth).
function filterRow(t, cur, prev, bpp, out) {
  const paeth = (a, b, c) => {
    const p = a + b - c;
    const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
    return pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
  };
  for (let x = 0; x < cur.length; x++) {
    const a = x >= bpp ? cur[x - bpp] : 0;
    const b = prev ? prev[x] : 0;
    const c = x >= bpp && prev ? prev[x - bpp] : 0;
    let f = 0;
    if (t === 1) f = a;
    else if (t === 2) f = b;
    else if (t === 3) f = (a + b) >> 1;
    else if (t === 4) f = paeth(a, b, c);
    out[x] = (cur[x] - f) & 0xff;
  }
}

// Signed-byte sum of a filtered row (the PNG spec's minimum-sum heuristic).
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) s += row[i] < 128 ? row[i] : row[i] - 256;
  return Math.abs(s);
}

// Cost of a filtered row by distinct neighbouring byte pairs.
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
  }
  return n;
}

// Filter every row of `samples` (height rows of width*bpp) by `choice`:
// a fixed filter type, 'minsum' or 'pairs' (per-row choice).
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = [];
  for (let t = 0; t < 5; t++) { const r = new Uint8Array(stride + 1); r[0] = t; trial.push(r); }
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      const cost = choice === 'minsum' ? signedSum(trial[t].subarray(1)) : pairsOf(trial[t].subarray(1), seen, ++stamp);
      if (cost < best) { best = cost; type = t; }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ------------------------------------------------------- colour forms ----

function wordsOf(rgba) {
  const at = rgba.byteOffset % 4 === 0 ? rgba : rgba.slice();
  return new Uint32Array(at.buffer, at.byteOffset, at.length >>> 2);
}

// Whether every pixel is opaque, whether every pixel is grey, and the colours
// when there are at most 256 of them.
function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  const colours = many ? null : [...counts.keys()].map((c) => {
    const b = new Uint8Array(Uint32Array.of(c).buffer);
    return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
  });
  return { opaque, grey, colours };
}

// The one fully transparent value the image may key by tRNS instead of an
// alpha channel, or null.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

function paletteOrder(colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}

function paletteForm(rgba, colours, order) {
  const entries = paletteOrder(colours, order);
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0];
    plte[i * 3 + 1] = c.rgba[1];
    plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}

// The lossless forms an image can take: palette (at most 256 colours), then
// grey / grey+alpha / RGB / RGBA, with a tRNS key where one applies.
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const order of ['count', 'luminance']) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters: [0] });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: [0, 'pairs'] });
  return forms;
}

function pngOfForm(width, height, form, idat) {
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---------------------------------------------------------- deflate ----
// Zopfli-style deflate (hash-chain LZ77, DP optimal parse, package-merge
// dynamic Huffman, fixed/stored fallbacks). Ported verbatim from the
// dev-tested implementation; round-trip verified against Node inflate.

// zopfli-lite: optimal-parsing deflate in pure JS (dev version).
// Goal: near-zopfli compression of PNG filtered data, fast enough for 8 images in 60 s.
// Design: per-block (fixed size) LZ77 via hash chains, DP optimal parse with a
// length/dist cost model, dynamic Huffman (package-merge, max 15 bits), 2 iterations
// (fixed-Huffman costs, then costs from the rebuilt tables). Fallbacks: fixed block,
// stored block. Output is a raw deflate stream; deflateZlib wraps it in zlib.

// ---- deflate tables ----
const LEN_BASE = [3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
const LEN_EXTRA = [0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
const DIST_BASE = [1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
const DIST_EXTRA = [0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];

// Precomputed symbol lookups (built once): length symbol per length 3..258,
// distance symbol per distance 1..32768.
const LEN_SYM = (() => { const t = new Uint16Array(259); for (let l = 3; l <= 258; l++) t[l] = lengthSymbol(l); return t; })();
const DIST_SYM = (() => { const t = new Uint16Array(32769); for (let d = 1; d <= 32768; d++) t[d] = distSymbol(d); return t; })();

function lengthSymbol(len) {
  // len 3..258 -> symbol 257..285
  if (len >= 258) return 285;
  let lo = 0, hi = 28;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (LEN_BASE[mid] <= len) lo = mid; else hi = mid - 1; }
  return 257 + lo;
}
function distSymbol(dist) {
  let lo = 0, hi = 29;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (DIST_BASE[mid] <= dist) lo = mid; else hi = mid - 1; }
  return lo;
}
// Cost (in bits, including extra bits) of encoding a match of length len at distance dist,
// given per-symbol bit costs litlenCost[257..285], distCost[0..29].
function matchCost(len, dist, litlenCost, distCost) {
  const ls = lengthSymbol(len);
  const ds = distSymbol(dist);
  return litlenCost[ls] + LEN_EXTRA[ls - 257] + distCost[ds] + DIST_EXTRA[ds];
}

// ---- bit writer (LSB-first) ----
class BitWriter {
  constructor() { this.bytes = []; this.acc = 0; this.nbits = 0; }
  writeBits(value, count) {
    this.acc |= (value & ((count === 32 ? 0xffffffff : (1 << count) - 1))) << this.nbits;
    this.nbits += count;
    while (this.nbits >= 8) { this.bytes.push(this.acc & 0xff); this.acc >>>= 8; this.nbits -= 8; }
  }
  writeBitsRev(value, count) { // Huffman codes are written MSB-first
    for (let i = count - 1; i >= 0; i--) this.writeBits((value >>> i) & 1, 1);
  }
  alignByte() { if (this.nbits > 0) { this.bytes.push(this.acc & 0xff); this.acc = 0; this.nbits = 0; } }
  get length() { return this.bytes.length + (this.nbits > 0 ? 1 : 0); }
  // Exact number of bits written so far (blocks are bit-packed; only the final
  // stream is byte-aligned).
  bitLength() { return this.bytes.length * 8 + this.nbits; }
  // Bytes including the pending partial byte (not aligned; for appending to a
  // shared bit writer).
  bytesWithPartial() {
    const out = new Uint8Array(this.bytes.length + (this.nbits > 0 ? 1 : 0));
    out.set(this.bytes);
    if (this.nbits > 0) out[this.bytes.length] = this.acc & 0xff;
    return out;
  }
  // Append the first bitLength bits of bytes (LSB-first within each byte).
  writeBitArray(bytes, bitLength) {
    let remaining = bitLength;
    let idx = 0;
    while (remaining >= 8) { this.writeBits(bytes[idx], 8); idx++; remaining -= 8; }
    if (remaining > 0) this.writeBits(bytes[idx] & ((1 << remaining) - 1), remaining);
  }
  toUint8() { this.alignByte(); return Uint8Array.from(this.bytes); }
}

// ---- Huffman: package-merge (Larmore & Hirschberg, as in FFmpeg's
// mjpegenc_huffman_compute_bits), length-limited and optimal.
// Returns Uint8Array of code lengths (0 = unused) for symbols with freq > 0.
// Caller must ensure at least 1 active symbol; 1 symbol -> length 1.
function huffmanLengths(freqs, maxLen) {
  const n = freqs.length;
  const active = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) active.push(i);
  const lengths = new Uint8Array(n);
  if (active.length === 0) return lengths;
  if (active.length === 1) { lengths[active[0]] = 1; return lengths; }
  // Singletons sorted by weight (ties by symbol, for determinism).
  const singles = active.slice().sort((a, b) => freqs[a] - freqs[b] || a - b)
    .map((s) => ({ w: freqs[s], syms: [s] }));
  let from = []; // previous list of items, sorted by weight
  let to = [];
  for (let times = 0; times <= maxLen; times++) {
    to = [];
    let i = times < maxLen ? 0 : singles.length; // last round adds no singletons
    let j = 0;
    while (i < singles.length || j + 1 < from.length) {
      if (i < singles.length && (j + 1 >= from.length || singles[i].w < from[j].w + from[j + 1].w)) {
        to.push(singles[i]);
        i++;
      } else {
        const a = from[j], b = from[j + 1];
        to.push({ w: a.w + b.w, syms: a.syms.concat(b.syms) });
        j += 2;
      }
    }
    from = to;
  }
  // Take the first min(size-1, nitems) items of the final list; a symbol's code
  // length is how many times it occurs in them.
  const take = Math.min(active.length - 1, from.length);
  for (let k = 0; k < take; k++) for (const s of from[k].syms) lengths[s]++;
  for (const s of active) if (lengths[s] === 0) lengths[s] = 1;
  return lengths;
}

// Canonical codes from lengths: returns {codes: Uint16Array, lengths}.
function canonicalCodes(lengths) {
  const n = lengths.length;
  const codes = new Uint16Array(n);
  let maxLen = 0;
  for (let i = 0; i < n; i++) if (lengths[i] > maxLen) maxLen = lengths[i];
  const blCount = new Uint16Array(maxLen + 1);
  for (let i = 0; i < n; i++) if (lengths[i] > 0) blCount[lengths[i]]++;
  const nextCode = new Uint16Array(maxLen + 1);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) { code = (code + blCount[bits - 1]) << 1; nextCode[bits] = code; }
  for (let i = 0; i < n; i++) {
    const len = lengths[i];
    if (len > 0) { codes[i] = nextCode[len]; nextCode[len]++; }
  }
  return { codes, lengths };
}

// Fixed Huffman tables (RFC 1951).
function fixedLitLen() {
  const lengths = new Uint8Array(288);
  for (let i = 0; i < 144; i++) lengths[i] = 8;
  for (let i = 144; i < 256; i++) lengths[i] = 9;
  for (let i = 256; i < 280; i++) lengths[i] = 7;
  for (let i = 280; i < 288; i++) lengths[i] = 8;
  return canonicalCodes(lengths);
}
function fixedDist() {
  const lengths = new Uint8Array(32).fill(5);
  return canonicalCodes(lengths);
}

// Fixed tables, built once: encodeFixed used to rebuild them per block.
const FIXED_LIT = fixedLitLen();
const FIXED_DIST = fixedDist();


// ---- LZ77 match finder (hash chains) ----
const HASH_BITS = 15;
const HASH_SIZE = 1 << HASH_BITS;
const HASH_MASK = HASH_SIZE - 1;

class Matcher {
  constructor(data) {
    this.d = data;
    this.n = data.length;
    this.head = new Int32Array(HASH_SIZE).fill(-1);
    this.prev = new Int32Array(data.length);
    this.matchLen = new Uint16Array(data.length);
    this.matchDist = new Uint16Array(data.length);
  }
  hashAt(i) {
    const d = this.d;
    return (((d[i] << 10) ^ (d[i + 1] << 5) ^ d[i + 2]) & HASH_MASK);
  }
  // Find matches for every position in [from, to). Chain limit and good-match early exit.
  find(from, to, chainLimit = 96, goodLen = 48, goodExtra = 32) {
    const d = this.d, n = this.n;
    const head = this.head, prev = this.prev;
    const mLen = this.matchLen, mDist = this.matchDist;
    for (let i = from; i < to; i++) {
      if (i + 3 > n) { mLen[i] = 0; mDist[i] = 0; continue; }
      // Inlined hashAt(i): the 3-byte hash, kept identical to the method.
      const h = (((d[i] << 10) ^ (d[i + 1] << 5) ^ d[i + 2]) & HASH_MASK);
      let best = 0, bestDist = 0;
      let cand = head[h];
      let chain = 0;
      let remaining = chainLimit;
      const maxDist = Math.min(i, 32768);
      const limit = i + 258 > n ? n - i : 258;
      while (cand >= 0 && chain < remaining) {
        const dist = i - cand;
        if (dist > maxDist) break;
        // quick check: first byte beyond current best must match
        if (best < limit && d[cand + best] === d[i + best]) {
          let len = 0;
          // unrolled 4-byte-at-a-time comparison
          const lim4 = limit - 3;
          while (len < lim4 && d[cand + len] === d[i + len] && d[cand + len + 1] === d[i + len + 1] && d[cand + len + 2] === d[i + len + 2] && d[cand + len + 3] === d[i + len + 3]) len += 4;
          while (len < limit && d[cand + len] === d[i + len]) len++;
          if (len > best || (len === best && dist < bestDist)) {
            best = len; bestDist = dist;
            // A good match found: only scan a few more candidates for something better.
            if (len >= goodLen) remaining = Math.min(remaining, chain + goodExtra);
          }
        }
        cand = prev[cand];
        chain++;
      }
      // insert current position into the chain
      prev[i] = head[h];
      head[h] = i;
      mLen[i] = best >= 3 ? best : 0;
      mDist[i] = bestDist;
    }
  }
}

// ---- optimal-parse DP ----
// Candidate match lengths for a longest match of L, cached per L: the exact
// sequence optimalParse used to build inline (3..12, length-symbol range
// ends in (12, L], then L and L-1), so the parse decisions are unchanged,
// but short-match positions skip the 21-entry ends scan.
const CAND_CACHE = new Array(259);
function candsFor(L) {
  let c = CAND_CACHE[L];
  if (c) return c;
  c = [];
  if (L >= 64) {
    // Long run: intermediate lengths almost never beat the full run here;
    // keep only short starts, far ends and the full length. Measured cost
    // on the practice set is ~+0.2% size for ~7% less CPU.
    for (let l = 3; l <= 6; l++) c.push(l);
    for (let e = 0; e < LEN_ENDS.length; e++) {
      const len = LEN_ENDS[e];
      if (len <= 32 || len > L) continue;
      c.push(len);
    }
    c.push(L);
  } else {
    const top = L < 12 ? L : 12;
    for (let l = 3; l <= top; l++) c.push(l);
    for (let e = 0; e < LEN_ENDS.length; e++) {
      const len = LEN_ENDS[e];
      if (len <= 12 || len > L) continue;
      c.push(len);
    }
    if (L > 12) { c.push(L); if (L - 1 > 12) c.push(L - 1); }
  }
  CAND_CACHE[L] = c;
  return c;
}

// Parse one block [from, to) of data with the given symbol costs.
// litlenCost[288], distCost[32] are per-symbol bit costs (length/dist symbols include
// their extra bits via matchCost). Returns {ops, litFreq, distFreq, bits} where ops is
// an array of [len, dist] pairs (len 1 = literal with dist = byte value).
function optimalParse(data, from, to, matcher, litlenCost, distCost) {
  const n = to - from;
  // Per-length match symbol cost (length symbol + its extra bits) and per-distance
  // match symbol cost (distance symbol + its extra bits), for this cost model.
  const lenCost = new Float64Array(259);
  for (let l = 3; l <= 258; l++) {
    const ls = LEN_SYM[l];
    lenCost[l] = litlenCost[ls] + LEN_EXTRA[ls - 257];
  }
  const distCostArr = new Float64Array(32769);
  for (let d = 1; d <= 32768; d++) {
    const ds = DIST_SYM[d];
    distCostArr[d] = distCost[ds] + DIST_EXTRA[ds];
  }
  const costs = new Float64Array(n + 1);
  costs.fill(Infinity);
  costs[0] = 0;
  const decLen = new Uint16Array(n + 1); // bytes consumed to reach position j
  const decDist = new Uint16Array(n + 1);
  const d = data;
  const mLen = matcher.matchLen, mDist = matcher.matchDist;
  for (let i = 0; i < n; i++) {
    const base = costs[i];
    if (base === Infinity) continue;
    const pos = from + i;
    // literal
    const litC = base + litlenCost[d[pos]];
    if (litC < costs[i + 1]) { costs[i + 1] = litC; decLen[i + 1] = 1; decDist[i + 1] = d[pos]; }
    // match: try fine-grained short lengths, length-symbol range ends, and L itself
    const L = mLen[pos];
    if (L >= 3) {
      const dist = mDist[pos];
      const dc = distCostArr[dist];
      const cands = candsFor(L);
      for (let k = 0; k < cands.length; k++) {
        const len = cands[k];
        const c = base + lenCost[len] + dc;
        if (c < costs[i + len]) { costs[i + len] = c; decLen[i + len] = len; decDist[i + len] = dist; }
      }
    }
  }
  // backtrack
  const ops = [];
  let j = n;
  while (j > 0) {
    const len = decLen[j];
    const dist = decDist[j];
    if (len === 1) ops.push([1, dist]); // literal byte in dist slot
    else ops.push([len, dist]);
    j -= len;
  }
  ops.reverse();
  return { ops, bits: costs[n] };
}

// Count symbol frequencies of a parse.
function countFreq(ops) {
  const litFreq = new Uint32Array(288);
  const distFreq = new Uint32Array(32);
  for (const [len, dist] of ops) {
    if (len === 1) litFreq[dist]++;
    else {
      litFreq[lengthSymbol(len)]++;
      distFreq[distSymbol(dist)]++;
    }
  }
  litFreq[256]++; // end of block
  return { litFreq, distFreq };
}

// Symbol bit costs from code lengths (for the next DP iteration).
function costsFromLengths(lengths, extra) {
  const out = new Float64Array(lengths.length);
  for (let i = 0; i < lengths.length; i++) out[i] = lengths[i] === 0 ? 1e9 : lengths[i];
  return out;
}

// ---- block encoder ----
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
const LEN_ENDS = [10, 12, 14, 16, 18, 22, 26, 30, 34, 42, 50, 58, 66, 82, 98, 114, 130, 162, 194, 226, 258];

// RLE-encode a sequence of code lengths into CL symbols (values 0..18 with extras).
function rleLengths(lengths) {
  const syms = []; // [symbol, extraValue, extraBits]
  let i = 0;
  const n = lengths.length;
  while (i < n) {
    const v = lengths[i];
    let j = i + 1;
    while (j < n && lengths[j] === v) j++;
    let run = j - i;
    if (v === 0) {
      while (run >= 11) { const c = Math.min(run, 138); syms.push([18, c - 11, 7]); run -= c; }
      if (run >= 3) { syms.push([17, run - 3, 3]); run = 0; }
      while (run > 0) { syms.push([0, 0, 0]); run--; }
    } else {
      syms.push([v, 0, 0]);
      run--;
      while (run >= 3) { const c = Math.min(run, 6); syms.push([16, c - 3, 2]); run -= c; }
      while (run > 0) { syms.push([v, 0, 0]); run--; }
    }
    i = j;
  }
  return syms;
}

function writeSymbol(w, code, len, extraValue, extraBits) {
  w.writeBitsRev(code, len);
  if (extraBits > 0) w.writeBits(extraValue, extraBits);
}

// Encode the parsed ops as a dynamic Huffman block. bfinal 0/1.
function encodeDynamic(w, bfinal, ops, litLengths, distLengths) {
  const lit = canonicalCodes(litLengths);
  const dist = canonicalCodes(distLengths);
  // Trim trailing zero lengths (but keep at least EOB 256 in lit, and >= 1 dist code).
  let litCount = 288;
  while (litCount > 257 && litLengths[litCount - 1] === 0) litCount--;
  let distCount = 32;
  while (distCount > 1 && distLengths[distCount - 1] === 0) distCount--;
  const allLengths = [];
  for (let i = 0; i < litCount; i++) allLengths.push(litLengths[i]);
  for (let i = 0; i < distCount; i++) allLengths.push(distLengths[i]);
  const rle = rleLengths(allLengths);
  const clFreq = new Uint32Array(19);
  for (const [s] of rle) clFreq[s]++;
  let clLengths = huffmanLengths(clFreq, 7);
  // Ensure at least 2 CL symbols (deflate decoders expect a usable CL code).
  let clActive = 0;
  for (let i = 0; i < 19; i++) if (clLengths[i] > 0) clActive++;
  if (clActive === 1) {
    for (let i = 0; i < 19; i++) if (clLengths[i] === 0) { clLengths[i] = 1; break; }
  }
  const cl = canonicalCodes(clLengths);
  let clCount = 19;
  while (clCount > 4 && clLengths[CL_ORDER[clCount - 1]] === 0) clCount--;
  w.writeBits(bfinal, 1);
  w.writeBits(2, 2); // BTYPE dynamic
  w.writeBits(litCount - 257, 5);
  w.writeBits(distCount - 1, 5);
  w.writeBits(clCount - 4, 4);
  for (let i = 0; i < clCount; i++) w.writeBits(clLengths[CL_ORDER[i]], 3);
  for (const [s, ev, eb] of rle) { w.writeBitsRev(cl.codes[s], clLengths[s]); if (eb > 0) w.writeBits(ev, eb); }
  for (const [len, dd] of ops) {
    if (len === 1) {
      w.writeBitsRev(lit.codes[dd], litLengths[dd]);
    } else {
      const ls = lengthSymbol(len);
      writeSymbol(w, lit.codes[ls], litLengths[ls], len - LEN_BASE[ls - 257], LEN_EXTRA[ls - 257]);
      const ds = distSymbol(dd);
      writeSymbol(w, dist.codes[ds], distLengths[ds], dd - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  w.writeBitsRev(lit.codes[256], litLengths[256]); // end of block
}

function encodeFixed(w, bfinal, ops) {
  const lit = FIXED_LIT;
  const dist = FIXED_DIST;
  w.writeBits(bfinal, 1);
  w.writeBits(1, 2); // BTYPE fixed
  for (const [len, d] of ops) {
    if (len === 1) {
      w.writeBitsRev(lit.codes[d], lit.lengths[d]);
    } else {
      const ls = lengthSymbol(len);
      writeSymbol(w, lit.codes[ls], lit.lengths[ls], len - LEN_BASE[ls - 257], LEN_EXTRA[ls - 257]);
      const ds = distSymbol(d);
      writeSymbol(w, dist.codes[ds], dist.lengths[ds], d - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  w.writeBitsRev(lit.codes[256], lit.lengths[256]);
}

function encodeStored(w, bfinal, data, from, to) {
  let pos = from;
  while (true) {
    const chunk = Math.min(65535, to - pos);
    const last = pos + chunk >= to;
    w.writeBits(bfinal && last ? 1 : 0, 1);
    w.writeBits(0, 2);
    w.alignByte();
    w.bytes.push(chunk & 0xff, (chunk >> 8) & 0xff, (~chunk) & 0xff, ((~chunk) >> 8) & 0xff);
    for (let i = 0; i < chunk; i++) w.bytes.push(data[pos + i]);
    pos += chunk;
    if (last) break;
  }
}

// Bit cost of a stored encoding of [from, to) starting at stream bit position startBit.
function storedBits(data, from, to, startBit) {
  const chunks = Math.ceil(Math.max(1, to - from) / 65535);
  const pad = (8 - ((startBit + 3) % 8)) % 8;
  return 3 + pad + (to - from + 5 * chunks) * 8;
}

// Encode one block's ops; returns the shortest of dynamic / fixed / stored.
// Dynamic and fixed are returned as exact bit arrays (blocks are bit-packed, only
// the final stream is byte-aligned); stored is returned as a kind flag because its
// byte alignment depends on the shared stream position.
function encodeBlock(data, from, to, ops, litFreq, distFreq, bfinal, startBit) {
  const litLengths = huffmanLengths(litFreq, 15);
  const distLengths = huffmanLengths(distFreq, 15);
  const wd = new BitWriter();
  encodeDynamic(wd, bfinal, ops, litLengths, distLengths);
  const wf = new BitWriter();
  encodeFixed(wf, bfinal, ops);
  const dynBits = wd.bitLength();
  const fixBits = wf.bitLength();
  const stoBits = storedBits(data, from, to, startBit);
  if (stoBits < dynBits && stoBits < fixBits) return { kind: 'stored', bytes: null, bits: stoBits, litLengths, distLengths };
  if (dynBits <= fixBits) return { kind: 'dynamic', bytes: wd.bytesWithPartial(), bits: dynBits, litLengths, distLengths };
  return { kind: 'fixed', bytes: wf.bytesWithPartial(), bits: fixBits, litLengths, distLengths };
}

// ---- top level ----
// Compress data to a raw deflate stream. opts: {blockSize, iterations, chain, goodLen}
function deflateRaw(data, opts = {}) {
  const blockSize = opts.blockSize ?? 262144;
  const iterations = opts.iterations ?? 2;
  const chain = opts.chain ?? 96;
  const goodLen = opts.goodLen ?? 48;
  const n = data.length;
  if (n === 0) {
    const w = new BitWriter();
    encodeFixed(w, 1, []);
    return w.toUint8();
  }
  const matcher = new Matcher(data);
  const fixedLitCost = new Float64Array(288);
  const fixedDistCost = new Float64Array(32);
  for (let i = 0; i < 288; i++) fixedLitCost[i] = FIXED_LIT.lengths[i];
  for (let i = 0; i < 32; i++) fixedDistCost[i] = 5;
  const outW = new BitWriter();
  for (let from = 0; from < n; from += blockSize) {
    const to = Math.min(n, from + blockSize);
    const bfinal = to >= n ? 1 : 0;
    matcher.find(from, to, chain, goodLen, opts.goodExtra ?? 32);
    let bestEnc = null;
    let litCost = fixedLitCost, distCost = fixedDistCost;
    for (let it = 0; it < iterations; it++) {
      const { ops } = optimalParse(data, from, to, matcher, litCost, distCost);
      const { litFreq, distFreq } = countFreq(ops);
      if (distFreq.every((f) => f === 0)) distFreq[0] = 1; // need >= 1 dist code
      const enc = encodeBlock(data, from, to, ops, litFreq, distFreq, bfinal, outW.bitLength());
      if (bestEnc === null || enc.bits < bestEnc.bits) bestEnc = enc;
      // Next iteration's costs from this parse's dynamic tables, reusing the
      // lengths encodeBlock already computed (same frequencies, same lengths).
      litCost = costsFromLengths(enc.litLengths);
      distCost = costsFromLengths(enc.distLengths);
    }
    if (bestEnc.kind === 'stored') encodeStored(outW, bfinal, data, from, to);
    else outW.writeBitArray(bestEnc.bytes, bestEnc.bits);
  }
  return outW.toUint8();
}

// Compress data to a zlib stream (0x78 0x9C header + raw deflate + adler32).
function deflateZlib(data, opts = {}) {
  const raw = deflateRaw(data, opts);
  const out = new Uint8Array(raw.length + 6);
  out[0] = 0x78; out[1] = 0x9c;
  out.set(raw, 2);
  const a = adler32(data);
  out[out.length - 4] = (a >>> 24) & 0xff;
  out[out.length - 3] = (a >>> 16) & 0xff;
  out[out.length - 2] = (a >>> 8) & 0xff;
  out[out.length - 1] = a & 0xff;
  return out;
}

// ---------------------------------------------------------------- main ----

// Deflate settings (tuned on the kit practice set). The original chain-1024
// build took ~31 s locally and timed out in the 1-CPU sandbox; the speed
// levers are: chain 48 (the hash-chain search dominated the profile),
// goodExtra 8 (stop scanning soon after a good match), and the L>=64
// candidate cut below. Practice total 552,943 bytes / score 700,933 (see
// HANDOFF), single-core CPU ~15 s — roughly half the original's time at
// ~2.5% larger output. Fixed constants only: nothing here depends on the
// clock, so two runs write identical bytes.
const DEFLATE_OPTS = { chain: 48, goodLen: 48, goodExtra: 8, iterations: 2, blockSize: 262144 };

function squeezeOne(id, inputDir, outputDir) {
  const src = readFileSync(join(inputDir, id, 'image.png'));
  const dec = decodePng(new Uint8Array(src));
  if (!dec.ok) throw new Error(`${id}: decode failed (${dec.why})`);
  const { rgba, width, height } = dec;
  const forms = formsOf(rgba);
  // Screen every (form, filter) by zlib level 6 size; the level-6 ranking
  // matched the custom deflate's ranking on every practice image. Compare
  // the whole file size, not the IDAT alone: a palette form pays its PLTE
  // (and tRNS) chunk, which can outweigh a slightly smaller IDAT.
  const totalSize = (form, z6len) => {
    let s = 8 + 25 + 12 + z6len + 12; // signature + IHDR + IDAT + IEND
    if (form.plte !== null) s += 12 + form.plte.length;
    if (form.trns !== null) s += 12 + form.trns.length;
    return s;
  };
  let best = null;
  for (const form of forms) {
    for (const f of form.filters) {
      const raw = filtered(form.samples, width, height, form.bpp, f);
      const z6 = deflateSync(raw, { level: 6 });
      const cand = { form, f, raw, z6, total: totalSize(form, z6.length) };
      if (best === null || cand.total < best.total) best = cand;
    }
  }
  // Compress the winner with the custom deflate; keep the zlib level-6 bytes
  // as a deterministic fallback in case the custom stream ever loses.
  const custom = deflateZlib(best.raw, DEFLATE_OPTS);
  const idat = custom.length <= best.z6.length ? custom : best.z6;
  const out = pngOfForm(width, height, best.form, idat);
  const outDir = join(outputDir, id);
  mkdirSync(outDir, { recursive: true });
  writeFileSync(join(outDir, 'image.png'), out);
  return {
    id,
    inBytes: src.length,
    outBytes: out.length,
    colourType: best.form.colourType,
    filter: best.f,
    idatBytes: idat.length,
    customBytes: custom.length,
    zlib6Bytes: best.z6.length,
  };
}

function main() {
  const inputDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  const ids = readdirSync(inputDir, { withFileTypes: true })
    .filter((d) => d.isDirectory())
    .map((d) => d.name)
    .sort();
  const results = [];
  for (const id of ids) {
    const r = squeezeOne(id, inputDir, outputDir);
    results.push(r);
    console.log(`${r.id}: ${r.inBytes} -> ${r.outBytes} bytes (ct=${r.colourType}, filter=${r.filter}, idat=${r.idatBytes})`);
  }
  const totalIn = results.reduce((a, r) => a + r.inBytes, 0);
  const totalOut = results.reduce((a, r) => a + r.outBytes, 0);
  console.log(`total: ${totalIn} -> ${totalOut} bytes (${(100 * totalOut / totalIn).toFixed(1)}%)`);
}

main();
