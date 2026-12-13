import { useState, useRef, useEffect, useMemo } from "react";

// ===== 基本設定 =====
const GRID = 40; // マス目の間隔（画面上のピクセル）
const COLS = 16; // 横の点の数（減らすと素子が大きく表示される）
const ROWS = 10; // 縦の点の数
const DT = 1e-5; // 1ステップで進める時間（10マイクロ秒）
const HISTORY = 400; // グラフに残す点の数

// 素子の種類（unit: 画面に出す単位、scale: 計算用の単位への倍率）
const TYPES = {
  wire: { label: "導線", short: "W", unit: "", def: 0, scale: 1 },
  resistor: { label: "抵抗", short: "R", unit: "Ω", def: 100, scale: 1 },
  capacitor: { label: "コンデンサ", short: "C", unit: "µF", def: 100, scale: 1e-6 },
  inductor: { label: "コイル", short: "L", unit: "mH", def: 100, scale: 1e-3 },
  source: { label: "電源", short: "E", unit: "V", def: 5, scale: 1 },
};

const MODES = {
  dc: { label: "直流（DC）", sourceLabel: "直流電圧源", curLabel: "直流電流源", color: "#4fc3f7" },
  ac: { label: "交流（AC）", sourceLabel: "交流電圧源", curLabel: "交流電流源", color: "#c792ea" },
};

const SPEEDS = [
  { label: "ゆっくり", steps: 10 },
  { label: "普通", steps: 100 },
  { label: "速い", steps: 1000 },
];

const FORMS = [
  { id: "polar", label: "極座標形式（A∠θ）" },
  { id: "rect", label: "フェーザ形式（a + jb）" },
  { id: "exp", label: "指数関数形式（A e^jθ）" },
];

const key = (p) => `${p[0]},${p[1]}`;
const isSource = (e) => e.type === "source";
const isCurSrc = (e) => isSource(e) && e.kind === "I"; // 電流源（実効値を電流で決める電源）
const isVolSrc = (e) => isSource(e) && e.kind !== "I"; // 電圧源
// 2点目を縦か横にそろえる（斜めに置かないようにする）
const snap = (a, b) =>
  Math.abs(b[0] - a[0]) >= Math.abs(b[1] - a[1]) ? [b[0], a[1]] : [a[0], b[1]];
// 導線と同じ扱いになる素子（導線、0Ωの抵抗、0Hのコイル）
const isShort = (e) =>
  e.type === "wire" || ((e.type === "resistor" || e.type === "inductor") && !(e.value > 0));

// 素子を導線の上に置いたとき、重なった部分の導線を取り除く（素子が導線に組み込まれる）
// 例：導線 (2,2)-(8,2) の上に抵抗 (4,2)-(6,2) を置く → 導線 (2,2)-(4,2) と (6,2)-(8,2) が残る
function cutWires(elements, a, b, newId) {
  const c = a[1] === b[1] ? 0 : 1; // 0: 横向き（x が変わる）、1: 縦向き（y が変わる）
  const fixed = a[1 - c]; // 変わらないほうの座標
  const lo = Math.min(a[c], b[c]), hi = Math.max(a[c], b[c]);
  const pt = (v) => (c === 0 ? [v, fixed] : [fixed, v]);
  const out = [];
  for (const w of elements) {
    const sameLine = w.type === "wire" && w.a[1 - c] === fixed && w.b[1 - c] === fixed;
    const p = Math.min(w.a[c], w.b[c]), q = Math.max(w.a[c], w.b[c]);
    if (!sameLine || Math.max(p, lo) >= Math.min(q, hi)) { out.push(w); continue; } // 重なっていない
    if (p < lo) out.push({ ...w, id: newId(), a: pt(p), b: pt(lo) }); // 手前に残る部分
    if (hi < q) out.push({ ...w, id: newId(), a: pt(hi), b: pt(q) }); // 奥に残る部分
  }
  return out;
}

// 新しく置く線 a-b が、すでにある素子（導線以外）と同じ線の上で重なるか
function overlapsPart(elements, a, b) {
  const c = a[1] === b[1] ? 0 : 1;
  const fixed = a[1 - c];
  const lo = Math.min(a[c], b[c]), hi = Math.max(a[c], b[c]);
  return elements.some((e) => {
    if (e.type === "wire") return false;
    if (e.a[1 - c] !== fixed || e.b[1 - c] !== fixed) return false; // 同じ線の上にない
    const p = Math.min(e.a[c], e.b[c]), q = Math.max(e.a[c], e.b[c]);
    return Math.max(p, lo) < Math.min(q, hi); // 少しでも重なっている
  });
}

// 素子を長く引いたとき、記号のある真ん中だけを素子にして、両はしは導線にする
// 例：(0,0)-(5,0) に抵抗 → 導線 (0,0)-(2,0)、抵抗 (2,0)-(3,0)、導線 (3,0)-(5,0)
function splitLeads(a, b) {
  const c = a[1] === b[1] ? 0 : 1;
  const len = Math.abs(b[c] - a[c]);
  if (len <= 2) return { core: [a, b], leads: [] };
  const dir = Math.sign(b[c] - a[c]);
  const coreLen = len % 2 === 1 ? 1 : 2; // 記号が真ん中に来るように 1マス か 2マス
  const start = (len - coreLen) / 2;
  const at = (d) => { const q = [a[0], a[1]]; q[c] += dir * d; return q; };
  const p1 = at(start), p2 = at(start + coreLen);
  return { core: [p1, p2], leads: [[a, p1], [p2, b]] };
}

// 盤面にある回路がいくつに分かれているかを数える（つながっている素子どうしを1つと数える）
function countCircuits(elements) {
  const parent = {};
  const find = (k) => { while (parent[k] !== k) { parent[k] = parent[parent[k]]; k = parent[k]; } return k; };
  const gcd = (a, b) => (b === 0 ? a : gcd(b, a % b));
  for (const e of elements) {
    const pts = [key(e.a), key(e.b)];
    if (isShort(e)) { // 導線は途中の点でもつながる
      const dx = e.b[0] - e.a[0], dy = e.b[1] - e.a[1];
      const g = gcd(Math.abs(dx), Math.abs(dy)) || 1;
      for (let s = 1; s < g; s++) pts.push(key([e.a[0] + (dx / g) * s, e.a[1] + (dy / g) * s]));
    }
    for (const p of pts) if (!(p in parent)) parent[p] = p;
    for (const p of pts) { const ra = find(pts[0]), rb = find(p); if (ra !== rb) parent[rb] = ra; }
  }
  return new Set(Object.keys(parent).map(find)).size;
}

// ===== 数値の表示 =====
const PREFIXES = [
  [1e9, "G"], [1e6, "M"], [1e3, "k"], [1, ""],
  [1e-3, "m"], [1e-6, "µ"], [1e-9, "n"], [1e-12, "p"],
];
const prefixOf = (a) => PREFIXES.find(([s]) => a >= s) || PREFIXES[PREFIXES.length - 1];

// 実数を「12.3 mA」のような形にする
function fmt(x, unit) {
  if (x === null || x === undefined || Number.isNaN(x)) return "-";
  if (!isFinite(x)) return "∞";
  const a = Math.abs(Number(x.toPrecision(3))); // 丸めたあとの大きさで単位を選ぶ
  if (a < 1e-12) return `0 ${unit}`;
  const [s, p] = prefixOf(a);
  return `${(x / s).toPrecision(3)} ${p}${unit}`;
}

// 複素数を選んだ形式で表示する
function Cx({ z, unit, form, plain }) {
  if (!z) return "-";
  const mag = cabs(z);
  if (!isFinite(mag)) return "∞（開放）";
  if (mag < 1e-12) return `0 ${unit}`;
  const [s, p] = plain ? [1, ""] : prefixOf(Number(mag.toPrecision(3)));
  const u = `${p}${unit}`;
  const m = (mag / s).toPrecision(3);
  const th = carg(z);
  if (form === "polar") {
    const dg = (th * 180) / Math.PI;
    return `${m} ∠ ${Math.abs(dg) < 0.05 ? "0.0" : dg.toFixed(1)}° ${u}`;
  }
  if (form === "rect") {
    const clean = (x) => (Math.abs(x) < mag * 1e-4 ? 0 : x / s);
    const re = clean(z.re), im = clean(z.im);
    return `(${re.toPrecision(3)} ${im < 0 ? "−" : "+"} j${Math.abs(im).toPrecision(3)}) ${u}`;
  }
  const rad = Math.abs(th) < 1e-6 ? 0 : th;
  return (
    <>
      {m} e<sup>{rad < 0 ? "−" : ""}j{Math.abs(rad).toFixed(3)}</sup> {u}
    </>
  );
}

// ===== 複素数の計算 =====
const C = (re, im = 0) => ({ re, im });
const cadd = (a, b) => C(a.re + b.re, a.im + b.im);
const csub = (a, b) => C(a.re - b.re, a.im - b.im);
const cmul = (a, b) => C(a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re);
const cdiv = (a, b) => {
  const d = b.re * b.re + b.im * b.im;
  return C((a.re * b.re + a.im * b.im) / d, (a.im * b.re - a.re * b.im) / d);
};
const cabs = (a) => Math.hypot(a.re, a.im);
const carg = (a) => Math.atan2(a.im, a.re);

// ===== 回路の計算（修正節点解析法） =====

// 導線でつながった点を1つの「節点」にまとめる
// （導線の途中のマス目の点も、つながっているものとして扱う）
function buildNodes(elements) {
  const parent = {};
  const add = (k) => { if (!(k in parent)) parent[k] = k; };
  const find = (k) => {
    while (parent[k] !== k) { parent[k] = parent[parent[k]]; k = parent[k]; }
    return k;
  };
  const gcd = (a, b) => (b === 0 ? a : gcd(b, a % b));
  for (const e of elements) { add(key(e.a)); add(key(e.b)); }
  for (const e of elements) {
    if (!isShort(e)) continue;
    const dx = e.b[0] - e.a[0], dy = e.b[1] - e.a[1];
    const g = gcd(Math.abs(dx), Math.abs(dy)) || 1;
    for (let s = 1; s <= g; s++) {
      const k = key([e.a[0] + (dx / g) * s, e.a[1] + (dy / g) * s]);
      add(k);
      const ra = find(key(e.a)), rb = find(k);
      if (ra !== rb) parent[rb] = ra;
    }
  }
  // 基準（0V）にする点：最初の電源のマイナス側
  const src = elements.find(isSource);
  const first = elements.find((e) => !isShort(e));
  const ground = src ? find(key(src.b)) : first ? find(key(first.b)) : null;

  const index = {};
  let n = 0;
  for (const k in parent) {
    const r = find(k);
    if (r === ground || r in index) continue;
    index[r] = n++;
  }
  const nodeOf = (p) => {
    const r = find(key(p));
    return r === ground ? -1 : index[r];
  };
  return { n, nodeOf };
}

// 連立一次方程式 A x = z を解く（実数版：時間の計算用で速い）
function solve(A, z) {
  const m = z.length;
  for (let c = 0; c < m; c++) {
    let piv = c;
    for (let r = c + 1; r < m; r++) if (Math.abs(A[r][c]) > Math.abs(A[piv][c])) piv = r;
    if (Math.abs(A[piv][c]) < 1e-14) return null;
    [A[c], A[piv]] = [A[piv], A[c]];
    [z[c], z[piv]] = [z[piv], z[c]];
    for (let r = c + 1; r < m; r++) {
      const f = A[r][c] / A[c][c];
      if (f === 0) continue;
      for (let k = c; k < m; k++) A[r][k] -= f * A[c][k];
      z[r] -= f * z[c];
    }
  }
  const x = new Array(m).fill(0);
  for (let r = m - 1; r >= 0; r--) {
    let s = z[r];
    for (let k = r + 1; k < m; k++) s -= A[r][k] * x[k];
    x[r] = s / A[r][r];
  }
  return x;
}

// 連立一次方程式 A x = z を解く（ガウスの消去法・複素数対応）
function solveComplex(A, z) {
  const m = z.length;
  for (let c = 0; c < m; c++) {
    let piv = c;
    for (let r = c + 1; r < m; r++) if (cabs(A[r][c]) > cabs(A[piv][c])) piv = r;
    if (cabs(A[piv][c]) < 1e-15) return null;
    [A[c], A[piv]] = [A[piv], A[c]];
    [z[c], z[piv]] = [z[piv], z[c]];
    for (let r = c + 1; r < m; r++) {
      const f = cdiv(A[r][c], A[c][c]);
      if (f.re === 0 && f.im === 0) continue;
      for (let k = c; k < m; k++) A[r][k] = csub(A[r][k], cmul(f, A[c][k]));
      z[r] = csub(z[r], cmul(f, z[c]));
    }
  }
  const x = new Array(m).fill(C(0));
  for (let r = m - 1; r >= 0; r--) {
    let s = z[r];
    for (let k = r + 1; k < m; k++) s = csub(s, cmul(A[r][k], x[k]));
    x[r] = cdiv(s, A[r][r]);
  }
  return x;
}

// 素子のインピーダンス（交流）
function impedance(e, w) {
  const val = e.value * TYPES[e.type].scale;
  if (e.type === "resistor") return C(Math.max(val, 1e-6));
  if (e.type === "capacitor") return C(0, -1 / (w * Math.max(val, 1e-15)));
  if (e.type === "inductor") return C(0, w * Math.max(val, 1e-12));
  return null;
}

// 素子のアドミタンス（w = 0 なら直流：コンデンサは開放、コイルは短絡）
function admittance(e, w) {
  if (isShort(e)) return null;
  const val = e.value * TYPES[e.type].scale;
  if (e.type === "resistor") return C(1 / Math.max(val, 1e-6));
  if (e.type === "capacitor") return C(0, w * val);
  if (e.type === "inductor") return w === 0 ? C(1e9) : C(0, -1 / (w * Math.max(val, 1e-12)));
  return null;
}

// 定常状態の計算：直流（w=0）または交流フェーザ（電源は 実効値∠0°）
function steadyState(elements, w) {
  const { n, nodeOf } = buildNodes(elements);
  const vsrc = elements.filter((e) => isVolSrc(e) && nodeOf(e.a) !== nodeOf(e.b)); // 計算に使う電圧源
  const isrc = elements.filter(isCurSrc); // 電流源
  const sources = [...vsrc, ...isrc]; // 回路全体の値（合成インピーダンスなど）に使う電源
  const shorted = elements.filter((e) => isVolSrc(e) && nodeOf(e.a) === nodeOf(e.b));
  const m = n + vsrc.length;
  const results = {};
  if (sources.length === 0) return { results, sources, shorted };

  const A = Array.from({ length: m }, () => new Array(m).fill(C(0)));
  const z = new Array(m).fill(C(0));
  const addY = (i, j, y) => {
    if (i >= 0) A[i][i] = cadd(A[i][i], y);
    if (j >= 0) A[j][j] = cadd(A[j][j], y);
    if (i >= 0 && j >= 0) { A[i][j] = csub(A[i][j], y); A[j][i] = csub(A[j][i], y); }
  };
  for (let k = 0; k < n; k++) A[k][k] = cadd(A[k][k], C(1e-12));
  for (const e of elements) {
    const y = admittance(e, w);
    if (y) addY(nodeOf(e.a), nodeOf(e.b), y);
  }
  // 電源の値：交流は 実効値∠初期位相、直流はそのままの値
  const srcVal = (e) => {
    const ph = w > 0 ? ((e.phase || 0) * Math.PI) / 180 : 0;
    return C(e.value * Math.cos(ph), e.value * Math.sin(ph));
  };
  vsrc.forEach((e, k) => {
    const i = nodeOf(e.a), j = nodeOf(e.b), r = n + k;
    if (i >= 0) { A[i][r] = C(1); A[r][i] = C(1); }
    if (j >= 0) { A[j][r] = C(-1); A[r][j] = C(-1); }
    z[r] = srcVal(e);
  });
  for (const e of isrc) { // 電流源：1点目（a）から回路へ電流が流れ出る
    const i = nodeOf(e.a), j = nodeOf(e.b), cur = srcVal(e);
    if (i >= 0) z[i] = cadd(z[i], cur);
    if (j >= 0) z[j] = csub(z[j], cur);
  }
  const x = solveComplex(A, z);
  if (!x) return { results, sources, shorted, error: true };

  const volt = (p) => { const k = nodeOf(p); return k < 0 ? C(0) : x[k]; };
  for (const e of elements) {
    const v = csub(volt(e.a), volt(e.b));
    let i = null;
    const y = admittance(e, w);
    if (y) i = cmul(y, v);
    if (isVolSrc(e)) {
      const k = vsrc.indexOf(e);
      i = k >= 0 ? C(-x[n + k].re, -x[n + k].im) : null; // ＋端子から出ていく電流
    }
    if (isCurSrc(e)) i = srcVal(e);
    results[e.id] = { v, i, z: w > 0 && !isShort(e) ? impedance(e, w) : null };
  }
  // 電流源の電流の通り道がない（回路が切れている）と、電圧がとても大きくなる
  const open = isrc.some((e) => cabs(results[e.id].v) > 1e8 * Math.max(1, e.value));
  if (open) return { results: {}, sources, shorted, error: true, openI: true };
  // 交流では、素子を置いた向きによって角度が 180° ずれて見えないよう、
  // 各素子の電流の向きを「電源から流れ出る電流」とそろえて表示する（電圧も同じ向きで測る）
  if (w > 0 && sources.length > 0) {
    const iRef = results[sources[0].id] ? results[sources[0].id].i : null;
    for (const e of elements) {
      const r = results[e.id];
      if (isSource(e) || !r.i || !iRef || cabs(iRef) < 1e-15) continue;
      if (r.i.re * iRef.re + r.i.im * iRef.im < 0) {
        r.v = C(-r.v.re, -r.v.im);
        r.i = C(-r.i.re, -r.i.im);
      }
    }
  }
  return { results, sources, shorted };
}

// 時間を DT だけ進めて、各素子の瞬時の電圧・電流を求める
// sim = { t, vPrev: {id: コンデンサの前の電圧}, iPrev: {id: コイルの前の電流} }
function step(elements, nodes, sim, mode, freq) {
  const { n, nodeOf } = nodes;
  const sources = elements.filter((e) => isVolSrc(e) && nodeOf(e.a) !== nodeOf(e.b));
  const m = n + sources.length;
  const results = {};
  const shorted = elements.some((e) => isVolSrc(e) && nodeOf(e.a) === nodeOf(e.b));
  const shortMsg = shorted ? "電源がショートしています（導線や0Ωの抵抗だけで＋と−がつながっています）" : null;
  if (m === 0) return { results, error: shortMsg };

  const A = Array.from({ length: m }, () => new Array(m).fill(0));
  const z = new Array(m).fill(0);
  const addG = (i, j, g) => {
    if (i >= 0) A[i][i] += g;
    if (j >= 0) A[j][j] += g;
    if (i >= 0 && j >= 0) { A[i][j] -= g; A[j][i] -= g; }
  };
  const addI = (i, j, cur) => { // i→j へ流れる決まった電流
    if (i >= 0) z[i] -= cur;
    if (j >= 0) z[j] += cur;
  };
  for (let k = 0; k < n; k++) A[k][k] += 1e-12; // どこにもつながらない点対策（ごく小さい値にして、計算上のもれ電流を出さない）

  const t = sim.t + DT;
  for (const e of elements) {
    if (isShort(e)) continue;
    const i = nodeOf(e.a), j = nodeOf(e.b);
    const val = e.value * TYPES[e.type].scale;
    if (e.type === "resistor") addG(i, j, 1 / Math.max(val, 1e-6));
    if (e.type === "capacitor") {
      const g = Math.max(val, 1e-15) / DT;
      addG(i, j, g);
      addI(i, j, -g * (sim.vPrev[e.id] || 0));
    }
    if (e.type === "inductor") {
      const g = DT / Math.max(val, 1e-12);
      addG(i, j, g);
      addI(i, j, sim.iPrev[e.id] || 0);
    }
  }
  // 電源の今の値（交流は 実効値 × √2 が最大値）
  const srcNow = (e) => {
    const ph = ((e.phase || 0) * Math.PI) / 180;
    return mode === "dc" ? e.value : Math.SQRT2 * e.value * Math.sin(2 * Math.PI * freq * t + ph);
  };
  sources.forEach((e, k) => {
    const i = nodeOf(e.a), j = nodeOf(e.b), r = n + k;
    if (i >= 0) { A[i][r] += 1; A[r][i] += 1; }
    if (j >= 0) { A[j][r] -= 1; A[r][j] -= 1; }
    z[r] = srcNow(e);
  });
  for (const e of elements) { // 電流源：1点目（a）から回路へ電流が流れ出る
    if (!isCurSrc(e)) continue;
    addI(nodeOf(e.b), nodeOf(e.a), srcNow(e));
  }

  const x = solve(A, z);
  if (!x) return { results, error: "計算できません（電源どうしが直接つながっていませんか？）" };

  const volt = (p) => { const k = nodeOf(p); return k < 0 ? 0 : x[k]; };
  for (const e of elements) {
    const v = volt(e.a) - volt(e.b);
    const val = e.value * TYPES[e.type].scale;
    let i = null;
    if (isShort(e)) { results[e.id] = { v: 0, i: null }; continue; }
    if (e.type === "resistor") i = v / Math.max(val, 1e-6);
    if (e.type === "capacitor") i = (Math.max(val, 1e-15) / DT) * (v - (sim.vPrev[e.id] || 0));
    if (e.type === "inductor") i = (DT / Math.max(val, 1e-12)) * v + (sim.iPrev[e.id] || 0);
    if (isVolSrc(e)) {
      const k = sources.indexOf(e);
      i = k >= 0 ? -x[n + k] : null;
    }
    if (isCurSrc(e)) i = srcNow(e);
    results[e.id] = { v, i };
    if (e.type === "capacitor") sim.vPrev[e.id] = v;
    if (e.type === "inductor") sim.iPrev[e.id] = i;
  }
  sim.t = t;
  return { results, error: shortMsg };
}

// 導線の中を流れる電流を求める
// （素子の端子から出入りする電流を、導線の網目に一番自然な形で流す）
function wireFlows(elements, results) {
  const inj = {};
  const addInj = (p, v) => { const k = key(p); inj[k] = (inj[k] || 0) + v; };
  const gcd = (a, b) => (b === 0 ? a : gcd(b, a % b));
  const edges = [];
  for (const e of elements) {
    if (isShort(e)) {
      // 導線をマス目1つ分ずつの短い線に分ける
      const dx = e.b[0] - e.a[0], dy = e.b[1] - e.a[1];
      const g = gcd(Math.abs(dx), Math.abs(dy)) || 1;
      for (let s = 0; s < g; s++) {
        edges.push({
          id: `${e.id}-${s}`,
          eid: e.id,
          u: [e.a[0] + (dx / g) * s, e.a[1] + (dy / g) * s],
          v: [e.a[0] + (dx / g) * (s + 1), e.a[1] + (dy / g) * (s + 1)],
        });
      }
      continue;
    }
    const r = results[e.id];
    if (!r || r.i === null || !isFinite(r.i)) continue;
    if (isSource(e)) { addInj(e.a, r.i); addInj(e.b, -r.i); } // ＋端子から導線へ出ていく
    else { addInj(e.a, -r.i); addInj(e.b, r.i); } // a側の導線から素子へ入り、b側へ出る
  }
  if (edges.length === 0) return [];

  const idx = {}, pts = [];
  const idOf = (p) => { const k = key(p); if (!(k in idx)) { idx[k] = pts.length; pts.push(k); } return idx[k]; };
  edges.forEach((ed) => { ed.ui = idOf(ed.u); ed.vi = idOf(ed.v); });
  const par = pts.map((_, i) => i);
  const f = (x) => (par[x] === x ? x : (par[x] = f(par[x])));
  edges.forEach((ed) => { par[f(ed.ui)] = f(ed.vi); });
  const groups = {};
  pts.forEach((_, i) => { (groups[f(i)] = groups[f(i)] || []).push(i); });

  const psi = new Array(pts.length).fill(0);
  for (const members of Object.values(groups)) {
    if (members.length < 2) continue;
    const loc = {};
    members.forEach((g, j) => { loc[g] = j - 1; }); // 最初の点を基準にする
    const m = members.length - 1;
    const A = Array.from({ length: m }, () => new Array(m).fill(0));
    const z = new Array(m).fill(0);
    const root = f(members[0]);
    for (const ed of edges) {
      if (f(ed.ui) !== root) continue;
      const a = loc[ed.ui], b = loc[ed.vi];
      if (a >= 0) A[a][a] += 1;
      if (b >= 0) A[b][b] += 1;
      if (a >= 0 && b >= 0) { A[a][b] -= 1; A[b][a] -= 1; }
    }
    members.forEach((g, j) => { if (j > 0) z[j - 1] = inj[pts[g]] || 0; });
    const x = m > 0 ? solve(A, z) : [];
    if (!x) continue;
    members.forEach((g, j) => { psi[g] = j > 0 ? x[j - 1] : 0; });
  }
  return edges.map((ed) => ({ id: ed.id, eid: ed.eid, u: ed.u, v: ed.v, i: psi[ed.ui] - psi[ed.vi] }));
}

// ===== 向きの表示（直流の表と盤面の矢印） =====
// 画面上で from → to の向きを矢印で表す
const dirArrow = (from, to) =>
  to[0] > from[0] ? "→" : to[0] < from[0] ? "←" : to[1] > from[1] ? "↓" : "↑";
// 点 p が、もう片方の端 q から見てどちら側か
const sideName = (p, q) => (p[0] < q[0] ? "左" : p[0] > q[0] ? "右" : p[1] < q[1] ? "上" : "下");
// 素子の中を a→b の向きに流れる電流（電源は＋端子から出ていく電流なので向きが逆）
const flowAB = (e, r) => (r && r.i !== null && isFinite(r.i) ? (isSource(e) ? -r.i : r.i) : null);
// 「2.50 V（左が＋）」「25.0 mA →」のような表示を作る
function describe(e, r) {
  if (!r) return { v: "-", i: "-" };
  const tiny = (x) => Math.abs(x) < 1e-9; let v = tiny(r.v) ? "0 V" : fmt(Math.abs(r.v), "V"); // 誤差くらいの小さな値は 0 と表示
  if (Math.abs(r.v) > 1e-6) v += `（${r.v > 0 ? sideName(e.a, e.b) : sideName(e.b, e.a)}が＋）`;
  const f = flowAB(e, r);
  let i = "-";
  if (f !== null) {
    i = tiny(f) ? "0 A" : fmt(Math.abs(f), "A");
    if (Math.abs(f) > 1e-9) i += ` ${f > 0 ? dirArrow(e.a, e.b) : dirArrow(e.b, e.a)}`;
  }
  return { v, i };
}

// 盤面の素子の横に、実際に電流が流れている向きの矢印を出す
function CurrentArrows({ elements, results, peak }) {
  if (!(peak > 0)) return null;
  const out = [];
  for (const e of elements) {
    if (isShort(e)) continue;
    const f = flowAB(e, results[e.id]);
    if (f === null || Math.abs(f) < peak * 0.01) continue;
    const ax = e.a[0] * GRID, ay = e.a[1] * GRID, bx = e.b[0] * GRID, by = e.b[1] * GRID;
    const len = Math.hypot(bx - ax, by - ay);
    const nx = -(by - ay) / len, ny = (bx - ax) / len; // ラベルと反対側に出す
    const mx = (ax + bx) / 2 - nx * 20, my = (ay + by) / 2 - ny * 20;
    const ang = (Math.atan2(by - ay, bx - ax) * 180) / Math.PI + (f > 0 ? 0 : 180);
    out.push(
      <g key={e.id} transform={`translate(${mx},${my}) rotate(${ang})`} stroke="#ffd54f" fill="#ffd54f">
        <line x1={-9} y1={0} x2={4} y2={0} strokeWidth={2} />
        <polygon points="9,0 3,-4 3,4" stroke="none" />
      </g>,
    );
  }
  return <g pointerEvents="none">{out}</g>;
}

// 電流の流れを表す動く点
const DOT_GAP = 16; // 点の間隔（ピクセル）
const DOT_SPEED = 2.5; // 一番大きい電流のときの速さ（ピクセル/コマ）
function FlowDots({ flows, peak }) {
  if (!flows.length || !(peak > 0)) return null;
  const dots = [];
  for (const fl of flows) {
    const ratio = Math.abs(fl.i) / peak;
    if (ratio < 0.01) continue;
    const x1 = fl.u[0] * GRID, y1 = fl.u[1] * GRID, x2 = fl.v[0] * GRID, y2 = fl.v[1] * GRID;
    const len = Math.hypot(x2 - x1, y2 - y1);
    const start = ((fl.ph % DOT_GAP) + DOT_GAP) % DOT_GAP;
    for (let d = start; d < len; d += DOT_GAP) {
      dots.push(
        <circle key={`${fl.id}-${d.toFixed(1)}`} cx={x1 + ((x2 - x1) * d) / len} cy={y1 + ((y2 - y1) * d) / len}
          r={3} fill="#ffd54f" opacity={0.35 + 0.65 * Math.min(1, ratio)} />,
      );
    }
  }
  return <g pointerEvents="none">{dots}</g>;
}

// ===== 素子の絵 =====
function Symbol({ type, mode }) {
  const s = { stroke: "currentColor", strokeWidth: 2.5, fill: "none" };
  switch (type) {
    case "resistor":
      return <path {...s} d="M -18 0 L -15 -7 L -9 7 L -3 -7 L 3 7 L 9 -7 L 15 7 L 18 0" />;
    case "capacitor":
      return (
        <g {...s}>
          <line x1={-18} y1={0} x2={-4} y2={0} />
          <line x1={-4} y1={-11} x2={-4} y2={11} />
          <line x1={4} y1={-11} x2={4} y2={11} />
          <line x1={4} y1={0} x2={18} y2={0} />
        </g>
      );
    case "inductor":
      return <path {...s} d="M -18 0 a 4.5 4.5 0 0 1 9 0 a 4.5 4.5 0 0 1 9 0 a 4.5 4.5 0 0 1 9 0 a 4.5 4.5 0 0 1 9 0" />;
    case "isource": // 電流源：丸の中の矢印が電流の向き（1点目の側へ流れ出る）
      return (
        <g {...s}>
          <circle r={14} />
          <line x1={8} y1={0} x2={-6} y2={0} />
          <path d="M -8 0 L -2 -5 M -8 0 L -2 5" />
          <line x1={-18} y1={0} x2={-14} y2={0} />
          <line x1={14} y1={0} x2={18} y2={0} />
        </g>
      );
    case "source":
      return mode === "dc" ? (
        <g {...s}>
          <line x1={-18} y1={0} x2={-3} y2={0} />
          <line x1={-3} y1={-13} x2={-3} y2={13} />
          <line x1={3} y1={-6} x2={3} y2={6} strokeWidth={5} />
          <line x1={3} y1={0} x2={18} y2={0} />
        </g>
      ) : (
        <g {...s}>
          <circle r={14} />
          <path d="M -8 0 Q -4 -9 0 0 Q 4 9 8 0" />
          <line x1={-18} y1={0} x2={-14} y2={0} />
          <line x1={14} y1={0} x2={18} y2={0} />
        </g>
      );
    default:
      return null;
  }
}

function ElementView({ e, mode, selected, hot, onClick }) {
  const ax = e.a[0] * GRID, ay = e.a[1] * GRID;
  const bx = e.b[0] * GRID, by = e.b[1] * GRID;
  const len = Math.hypot(bx - ax, by - ay);
  const ang = (Math.atan2(by - ay, bx - ax) * 180) / Math.PI;
  const mx = (ax + bx) / 2, my = (ay + by) / 2;
  // ラベルは素子の横（直角方向）にずらして置く
  const nx = -(by - ay) / len, ny = (bx - ax) / len;
  const color = selected ? "#ffb02e" : hot ? "#ff6b6b"
    : e.type === "wire" ? "#9aa4b2" : isSource(e) ? MODES[mode].color : "#e6e9ef";
  const unit = isCurSrc(e) ? "A" : isSource(e) && mode === "ac" ? "V" : TYPES[e.type].unit;

  return (
    <g onClick={onClick} style={{ cursor: onClick ? "pointer" : "default", color }}>
      <g transform={`translate(${ax},${ay}) rotate(${ang})`}>
        {e.type === "wire" ? (
          <line x1={0} y1={0} x2={len} y2={0} stroke="currentColor" strokeWidth={2.5} />
        ) : (
          <>
            <line x1={0} y1={0} x2={len / 2 - 18} y2={0} stroke="currentColor" strokeWidth={2.5} />
            <line x1={len / 2 + 18} y1={0} x2={len} y2={0} stroke="currentColor" strokeWidth={2.5} />
            <g transform={`translate(${len / 2},0)`}>
              <Symbol type={isCurSrc(e) ? "isource" : e.type} mode={mode} />
            </g>
          </>
        )}
        {/* クリックしやすくするための透明な太線 */}
        <line x1={0} y1={0} x2={len} y2={0} stroke="transparent" strokeWidth={18} />
      </g>
      {isVolSrc(e) && (
        <text x={ax + (bx - ax) * 0.18 + nx * 14} y={ay + (by - ay) * 0.18 + ny * 14 + 5}
          fill="#ff9b9b" fontSize={16} textAnchor="middle" fontWeight="bold">+</text>
      )}
      {e.type !== "wire" && (
        <text x={mx + nx * (Math.abs(nx) > 0.5 ? 20 : 28)} y={my + ny * 28 + 5} fill={color} fontSize={14}
          textAnchor={Math.abs(nx) > 0.5 ? (nx > 0 ? "start" : "end") : "middle"}>
          {e.name} {e.value}{unit}
        </text>
      )}
    </g>
  );
}

// ===== 選んだ素子のグラフ（瞬時値） =====
function Graph({ data }) {
  const W = 300, H = 130;
  if (data.length < 2) return <div className="muted">再生すると時間変化のグラフが表示されます</div>;
  const t0 = data[0].t;
  const t1 = data[data.length - 1].t > t0 ? data[data.length - 1].t : t0 + 1e-9;
  const line = (getter, color) => {
    const vals = data.map(getter).filter((v) => v !== null && isFinite(v));
    const max = Math.max(1e-12, ...vals.map(Math.abs));
    const pts = data
      .filter((d) => getter(d) !== null && isFinite(getter(d)))
      .map((d) => `${((d.t - t0) / (t1 - t0)) * W},${H / 2 - (getter(d) / max) * (H / 2 - 6)}`)
      .join(" ");
    return { el: <polyline points={pts} fill="none" stroke={color} strokeWidth={2} />, max };
  };
  const v = line((d) => d.v, "#4fc3f7");
  const i = line((d) => d.i, "#ffb02e");
  return (
    <div>
      <svg width={W} height={H} className="graph">
        <line x1={0} y1={H / 2} x2={W} y2={H / 2} stroke="#444" />
        {v.el}
        {i.el}
      </svg>
      <div className="legend">
        <span style={{ color: "#4fc3f7" }}>━ 電圧（最大 {fmt(v.max, "V")}）</span>
        <span style={{ color: "#ffb02e" }}>━ 電流（最大 {fmt(i.max, "A")}）</span>
      </div>
      <div className="muted">瞬時値の変化（横軸：{fmt(t1 - t0, "s")} 分）</div>
    </div>
  );
}

// ===== フェーザ図と波形（交流・教科書風） =====
const COL_V = "#4fc3f7"; // 電圧の色
const COL_I = "#ffb02e"; // 電流の色
const deg = (z) => (carg(z) * 180) / Math.PI;

// 位相の差（-180°〜180°）
function phaseDiff(a, b) {
  let d = deg(a) - deg(b);
  while (d > 180) d -= 360;
  while (d <= -180) d += 360;
  return d;
}

// フェーザ図に出せる量の色
const COL_Z = "#81c784"; // インピーダンス
const COL_Y = "#f48fb1"; // アドミタンス
const COL_XL = "#ff8a65"; // 誘導性リアクタンス
const COL_XC = "#4dd0e1"; // 容量性リアクタンス

// フェーザ図：原点から矢印を描き、実軸からの角度を弧で表示
// items = [{ z: 複素数, color, label, L: 矢印の長さ, side: ラベルを出す側(1/-1), arcR: 角度の弧の半径(なければ弧なし) }]
function PhasorDiagram({ items }) {
  const W = 380, H = 270, cx = W / 2, cy = H / 2;
  // 文字どうしが重ならないように、重なりそうなら (dx, dy) の向きに少しずつずらす
  const placed = [];
  const spot = (x, y, dx, dy) => {
    for (let n = 0; n < 8 && placed.some(([px, py]) => Math.abs(px - x) < 22 && Math.abs(py - y) < 15); n++) {
      x += dx; y += dy;
    }
    placed.push([x, y]);
    return [x, y];
  };
  const arrow = ({ z, color, label, arcR, L, side }, k) => {
    if (!z || !isFinite(cabs(z)) || cabs(z) < 1e-15) return null;
    const th = carg(z);
    const x = cx + L * Math.cos(th), y = cy - L * Math.sin(th);
    const hx = 10 * Math.cos(th), hy = -10 * Math.sin(th);
    const px = 5 * Math.sin(th), py = 5 * Math.cos(th);
    const d = deg(z);
    const ax = cx + arcR * Math.cos(th), ay = cy - arcR * Math.sin(th);
    const mid = th / 2;
    const [lx, ly] = spot(cx + (L + 14) * Math.cos(th) - side * 13 * Math.sin(th),
      cy - (L + 14) * Math.sin(th) - side * 13 * Math.cos(th) + 5,
      -side * 15 * Math.sin(th), -side * 15 * Math.cos(th));
    const showArc = arcR && Math.abs(d) > 0.5;
    const [gx, gy] = showArc
      ? spot(cx + (arcR + 26) * Math.cos(mid), cy - (arcR + 26) * Math.sin(mid) + 4, 14 * Math.cos(mid), -14 * Math.sin(mid))
      : [0, 0];
    return (
      <g key={k}>
        {showArc && (
          <>
            <path d={`M ${cx + arcR} ${cy} A ${arcR} ${arcR} 0 0 ${th > 0 ? 0 : 1} ${ax} ${ay}`}
              fill="none" stroke={color} strokeWidth={1.2} strokeDasharray="3 3" />
            <text x={gx} y={gy}
              fill={color} fontSize={12} textAnchor="middle">{d < 0 ? "−" : ""}{Math.abs(d).toFixed(1)}°</text>
          </>
        )}
        <line x1={cx} y1={cy} x2={x} y2={y} stroke={color} strokeWidth={3} />
        <polygon points={`${x},${y} ${x - hx + px},${y - hy + py} ${x - hx - px},${y - hy - py}`} fill={color} />
        <text x={lx} y={ly}
          fill={color} fontSize={15} fontWeight="bold" fontStyle="italic" textAnchor="middle">{label}</text>
      </g>
    );
  };
  return (
    <svg width={W} height={H} className="chart">
      <defs>
        <marker id="ax" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto">
          <path d="M0,0 L10,5 L0,10 z" fill="#9aa4b2" />
        </marker>
      </defs>
      <line x1={14} y1={cy} x2={W - 14} y2={cy} stroke="#9aa4b2" markerEnd="url(#ax)" />
      <line x1={cx} y1={H - 10} x2={cx} y2={12} stroke="#9aa4b2" markerEnd="url(#ax)" />
      <text x={W - 16} y={cy + 18} fill="#9aa4b2" fontSize={12} textAnchor="end">実軸</text>
      <text x={cx + 8} y={20} fill="#9aa4b2" fontSize={12}>虚軸</text>
      <text x={cx - 8} y={cy + 16} fill="#9aa4b2" fontSize={12} textAnchor="end">O</text>
      {items.map(arrow)}
    </svg>
  );
}

// 波形：v = Vm sin(ωt + θv)、i = Im sin(ωt + θi) を ωt = 0〜5π/2 で描く
function WaveChart({ v, i }) {
  const W = 380, H = 220, left = 44, right = 14, top = 14, bottom = 30;
  const pw = W - left - right, ph = H - top - bottom, y0 = top + ph / 2;
  const XMAX = 2.5 * Math.PI;
  const X = (wt) => left + (wt / XMAX) * pw;
  const curve = (z, amp) => {
    if (!z || cabs(z) < 1e-15) return null;
    const th = carg(z);
    const pts = [];
    for (let k = 0; k <= 240; k++) {
      const wt = (k / 240) * XMAX;
      pts.push(`${X(wt)},${y0 - amp * Math.sin(wt + th)}`);
    }
    return pts.join(" ");
  };
  const aV = (ph / 2) * 0.9, aI = (ph / 2) * 0.65; // 電圧と電流の高さ（見やすいように別々の縮尺）
  const ticks = [
    [0.5, "π/2"], [1, "π"], [1.5, "3π/2"], [2, "2π"], [2.5, "5π/2"],
  ];
  const hline = (y, label, color) => (
    <g key={label}>
      <line x1={left} y1={y} x2={W - right} y2={y} stroke={color} strokeDasharray="3 4" opacity={0.5} />
      <text x={left - 6} y={y + 4} fill={color} fontSize={11} textAnchor="end">{label}</text>
    </g>
  );
  const pv = curve(v, aV), pi = curve(i, aI);
  return (
    <svg width={W} height={H} className="chart">
      {ticks.map(([m, t]) => (
        <g key={t}>
          <line x1={X(m * Math.PI)} y1={top} x2={X(m * Math.PI)} y2={top + ph} stroke="#3a4050" strokeDasharray="3 4" />
          <text x={X(m * Math.PI)} y={y0 + 16} fill="#9aa4b2" fontSize={11} textAnchor="middle">{t}</text>
        </g>
      ))}
      {pv && hline(y0 - aV, "Vm", COL_V)}
      {pv && hline(y0 + aV, "−Vm", COL_V)}
      {pi && hline(y0 - aI, "Im", COL_I)}
      {pi && hline(y0 + aI, "−Im", COL_I)}
      <line x1={left} y1={y0} x2={W - right} y2={y0} stroke="#9aa4b2" />
      <line x1={left} y1={top} x2={left} y2={top + ph} stroke="#9aa4b2" />
      <text x={left - 6} y={y0 + 4} fill="#9aa4b2" fontSize={11} textAnchor="end">O</text>
      <text x={W - right} y={H - 6} fill="#9aa4b2" fontSize={11} textAnchor="end">ωt [rad]</text>
      {pv && <polyline points={pv} fill="none" stroke={COL_V} strokeWidth={2.2} />}
      {pi && <polyline points={pi} fill="none" stroke={COL_I} strokeWidth={2.2} />}
    </svg>
  );
}

// ===== 使い方の説明（イラスト付き） =====
// 説明用の小さな盤面（マス目の点と素子を描く）
function Mini({ cols, rows, children, extra }) {
  const W = (cols - 1) * GRID + 40, H = (rows - 1) * GRID + 40;
  return (
    <svg width={W} height={H} className="chart mini">
      <g transform="translate(20,20)">
        {Array.from({ length: cols * rows }, (_, k) => (
          <circle key={k} cx={(k % cols) * GRID} cy={Math.floor(k / cols) * GRID} r={1.8} fill="#3a4050" />
        ))}
        {children}
      </g>
      {extra}
    </svg>
  );
}
const part = (type, a, b, name, value, mode = "dc") => (
  <ElementView e={{ id: name, type, a, b, name, value }} mode={mode} selected={false} hot={false} onClick={null} />
);
// 黄色い点（電流の流れ）を線に沿って並べる
const dotsOn = (pts) =>
  pts.map(([x1, y1, x2, y2], k) => {
    const len = Math.hypot(x2 - x1, y2 - y1) * GRID, n = Math.floor(len / DOT_GAP);
    return Array.from({ length: n }, (_, j) => (
      <circle key={`${k}-${j}`} cx={(x1 + ((x2 - x1) * (j + 0.5)) / n) * GRID}
        cy={(y1 + ((y2 - y1) * (j + 0.5)) / n) * GRID} r={3} fill="#ffd54f" />
    ));
  });
const Key = ({ k, label, wide }) => (
  <div className="keyitem">
    <span className={wide ? "keycap wide" : "keycap"}>{k}</span>
    <span>{label}</span>
  </div>
);

function HelpModal({ onClose }) {
  const v = C(Math.cos(-Math.PI / 6), Math.sin(-Math.PI / 6)); // 例：V̇ = 1∠−30°
  const i = C(Math.cos(Math.PI / 3), Math.sin(Math.PI / 3)); // 例：İ = 1∠60°
  return (
    <div className="overlay" onClick={onClose}>
      <div className="modal" onClick={(ev) => ev.stopPropagation()}>
        <div className="modal-head">
          <div className="title">使い方</div>
          <button onClick={onClose}>✕ 閉じる（Esc）</button>
        </div>

        <div className="help-item">
          <div className="help-pic">
            <Mini cols={6} rows={3}>
              {part("resistor", [1, 1], [4, 1], "R1", 100)}
              <circle cx={1 * GRID} cy={1 * GRID} r={7} fill="#ffb02e" />
              <circle cx={4 * GRID} cy={1 * GRID} r={9} fill="none" stroke="#ffb02e" strokeWidth={2} />
              <text x={1 * GRID} y={0.35 * GRID} fill="#ffb02e" fontSize={12} textAnchor="middle">① 始点</text>
              <text x={4 * GRID} y={0.35 * GRID} fill="#ffb02e" fontSize={12} textAnchor="middle">② 終点</text>
            </Mini>
          </div>
          <div className="help-text">
            <h3>1. 素子を置く</h3>
            <p>上のボタン（またはキー）で置きたい物を選び、マス目の点を <b>2回</b> クリックします。1回目が始点、2回目が終点です。</p>
            <p>クリックの代わりに <b>Enter</b> でも置けます。<b>矢印キー</b> でオレンジの丸を動かせば、マウスなしでも組めます。</p>
            <p>線は縦か横にまっすぐ置かれます。電圧源は <b>1点目が＋側</b>、電流源は <b>1点目の側へ電流が流れ出ます</b>。</p>
            <p>回路は <b>1つだけ</b> 作れます。2つ目からは、今ある回路のどこかにつながるように置いてください。</p>
          </div>
        </div>

        <div className="help-item">
          <div className="help-pic keys">
            <Key k="W" label="導線" />
            <Key k="R" label="抵抗" />
            <Key k="C" label="コンデンサ" />
            <Key k="L" label="コイル" />
            <Key k="E" label="電圧源" />
            <Key k="I" label="電流源" />
            <Key k="S" label="選択" />
            <Key k="D" label="削除" />
            <Key k="H" label="この説明" />
            <Key k="K" label="計算過程" />
            <Key k="↑↓←→" label="点を動かす" wide />
            <Key k="Enter" label="置く" wide />
            <Key k="Esc" label="やめる" wide />
          </div>
          <div className="help-text">
            <h3>2. キーボードで操作する</h3>
            <p>左のキーを押すと、道具がすぐ切り替わります。ボタンの右にも小さく書いてあります。</p>
            <p>同じ素子を続けて何個でも置けます。導線に戻すときは <b>W</b> です。</p>
            <p>数値の入力欄に文字を打っている間はキーが効きません。盤面をクリックしてから使ってください。</p>
          </div>
        </div>

        <div className="help-item">
          <div className="help-pic">
            <Mini cols={6} rows={2}>
              <line x1={0} y1={0.5 * GRID} x2={5 * GRID} y2={0.5 * GRID} stroke="#9aa4b2" strokeWidth={2.5} />
              <text x={2.5 * GRID} y={0.5 * GRID - 10} fill="#9aa4b2" fontSize={11} textAnchor="middle">先に導線を引いておく</text>
            </Mini>
            <div className="arrow-down">↓ 上に抵抗を置く</div>
            <Mini cols={6} rows={2}>
              <line x1={0} y1={0} x2={1 * GRID} y2={0} stroke="#9aa4b2" strokeWidth={2.5} />
              {part("resistor", [1, 0], [4, 0], "R1", 100)}
              <line x1={4 * GRID} y1={0} x2={5 * GRID} y2={0} stroke="#9aa4b2" strokeWidth={2.5} />
            </Mini>
          </div>
          <div className="help-text">
            <h3>3. 導線の上に素子を置く</h3>
            <p>すでに引いてある導線の上に素子を置くと、重なった部分の導線が自動で取り除かれ、素子がそのまま組み込まれます。</p>
            <p>導線の途中に別の導線をつないでも、きちんとつながったものとして計算されます。</p>
            <p>素子を長く引くと、記号のある真ん中だけが素子になり、<b>両はしは普通の導線</b> になります。その導線の上にも、あとから素子を置けます。</p>
            <p>素子どうしを <b>重ねて置くことはできません</b>。</p>
          </div>
        </div>

        <div className="help-item">
          <div className="help-pic modes-pic">
            <div className="mode-card" style={{ borderColor: MODES.dc.color }}>
              <div className="mode-name" style={{ background: MODES.dc.color }}>直流（DC）</div>
              <Mini cols={4} rows={2}>{part("source", [0, 0], [3, 0], "E1", 5, "dc")}</Mini>
            </div>
            <div className="mode-card" style={{ borderColor: MODES.ac.color }}>
              <div className="mode-name" style={{ background: MODES.ac.color }}>交流（AC）</div>
              <Mini cols={4} rows={2}>{part("source", [0, 0], [3, 0], "E1", 100, "ac")}</Mini>
            </div>
          </div>
          <div className="help-text">
            <h3>4. 直流と交流を切り替える</h3>
            <p>上の「直流（DC）」「交流（AC）」で切り替えます。盤面の枠の色と電源の記号が変わるので、今どちらか一目でわかります。</p>
            <p><b>直流</b>：合成抵抗と、各素子の電圧・電流がわかります。</p>
            <p><b>交流</b>：周波数 f・角周波数 ω・初期位相を設定でき、合成インピーダンス・合成アドミタンス、フェーザ図と波形がわかります。電源の値は <b>実効値</b> です。</p>
            <p>電源は <b>電圧源（E）</b> と <b>電流源（I）</b> から選べます。「電流が 2A 流れている」のように電流が決まっている問題では電流源を使います（電流を基準にするなら初期位相 0°）。</p>
          </div>
        </div>

        <div className="help-item">
          <div className="help-pic">
            <Mini cols={6} rows={4}>
              <line x1={0} y1={0} x2={5 * GRID} y2={0} stroke="#9aa4b2" strokeWidth={2.5} />
              <line x1={5 * GRID} y1={0} x2={5 * GRID} y2={3 * GRID} stroke="#9aa4b2" strokeWidth={2.5} />
              <line x1={0} y1={0} x2={0} y2={1 * GRID} stroke="#9aa4b2" strokeWidth={2.5} />
              <line x1={0} y1={2 * GRID} x2={0} y2={3 * GRID} stroke="#9aa4b2" strokeWidth={2.5} />
              <line x1={0} y1={3 * GRID} x2={1 * GRID} y2={3 * GRID} stroke="#9aa4b2" strokeWidth={2.5} />
              <line x1={4 * GRID} y1={3 * GRID} x2={5 * GRID} y2={3 * GRID} stroke="#9aa4b2" strokeWidth={2.5} />
              {part("source", [0, 1], [0, 2], "E1", 5)}
              {part("resistor", [1, 3], [4, 3], "R1", 100)}
              {dotsOn([[0, 1, 0, 0], [0, 0, 5, 0], [5, 0, 5, 3], [5, 3, 4, 3], [1, 3, 0, 3], [0, 3, 0, 2]])}
              <g transform={`translate(${2.5 * GRID},${2.5 * GRID}) rotate(180)`} stroke="#ffd54f" fill="#ffd54f">
                <line x1={-9} y1={0} x2={4} y2={0} strokeWidth={2} />
                <polygon points="9,0 3,-4 3,4" stroke="none" />
              </g>
            </Mini>
          </div>
          <div className="help-text">
            <h3>5. 再生して電流の流れを見る</h3>
            <p>「▶ 再生」を押すと時間が進み、<b>黄色い点</b> が電流の向きに流れます。電流が大きいほど速く明るく動きます。</p>
            <p>素子の横の <b>黄色い矢印</b> は、その素子に実際に流れている電流の向きです。</p>
            <p>速さは「ゆっくり／普通／速い」で変えられます。交流は最初から「ゆっくり」になります。</p>
          </div>
        </div>

        <div className="help-item">
          <div className="help-pic">
            <Mini cols={6} rows={2}>
              {part("resistor", [1, 0], [4, 0], "R1", 100)}
              <text x={4 * GRID + 8} y={-6} fill="#ff9b9b" fontSize={16} fontWeight="bold">+</text>
              <text x={1 * GRID - 18} y={-6} fill="#9aa4b2" fontSize={16} fontWeight="bold">−</text>
              <g transform={`translate(${2.5 * GRID},${-16}) rotate(180)`} stroke="#ffd54f" fill="#ffd54f">
                <line x1={-9} y1={0} x2={4} y2={0} strokeWidth={2} />
                <polygon points="9,0 3,-4 3,4" stroke="none" />
              </g>
            </Mini>
            <table className="mini-table">
              <tbody>
                <tr><td>R1</td><td>2.50 V（右が＋）</td><td>25.0 mA ←</td></tr>
              </tbody>
            </table>
          </div>
          <div className="help-text">
            <h3>6. 値の見方（直流）</h3>
            <p>「各素子の値」の表では、数字はいつもプラスで表示し、向きを言葉と矢印で表します。</p>
            <p><b>（右が＋）</b>：素子の右側のほうが電位が高い、という意味です。</p>
            <p><b>←</b>：電流が実際に左向きに流れている、という意味です。</p>
            <p>「回路全体」には、電源から見た <b>合成抵抗</b> が出ます（電源が1つのとき）。</p>
          </div>
        </div>

        <div className="help-item wide">
          <div className="help-text">
            <h3>7. フェーザ図と波形（交流）</h3>
            <p>交流モードでは、電源（または「選択」でクリックした素子）の電圧 V̇ と電流 İ を、教科書と同じ形のフェーザ図と波形で表示します。下の例は、コンデンサの電流が電圧より 90° 進んでいる様子です。</p>
            <p>表示形式（極座標・フェーザ・指数関数）は「回路全体」の欄で選べます。</p>
            <p>右上の <b>「📝 計算過程」</b>（K キー）を押すと、合成インピーダンス → 電源の電流 → 各素子の電圧・電流 と、手計算と同じ順番の式を別の画面で見られます（直流でも使えます）。</p>
          </div>
          <div className="help-pics-row">
            <PhasorDiagram items={[
              { z: v, color: COL_V, label: "V", arcR: 34, L: 105, side: 1 },
              { z: i, color: COL_I, label: "I", arcR: 52, L: 70, side: -1 },
            ]} />
            <WaveChart v={v} i={i} />
          </div>
        </div>

        <div className="help-item wide">
          <div className="help-text">
            <h3>8. 困ったときは</h3>
            <ul>
              <li><b>⚠ 電源がショートしています</b>：電源の＋と−が、導線や 0Ω の抵抗だけでつながっています。抵抗などを間に入れてください。</li>
              <li><b>合成抵抗が ∞（開放）</b>：どこかが切れていて、電流が流れ続けません。直流ではコンデンサも電流を通さないので ∞ になります。</li>
              <li><b>電源が2つ以上</b>あるときは、合成抵抗は表示されません（各素子の電圧・電流は表示されます）。</li>
              <li>回路を変えたあと値が「-」になったら、「▶ 再生」を押すと新しい値が出ます。</li>
              <li>組んだ回路と設定は、<b>自動で保存</b>されます。閉じても、次に開いたときに続きから使えます（保存先はそのブラウザの中なので、別のブラウザで開くと出てきません）。全部消したいときは「全消去」を押します。</li>
            </ul>
          </div>
        </div>
      </div>
    </div>
  );
}

// ===== 計算過程（直列・並列にまとめていく手計算の流れを、式で見せる） =====
const INF = C(Infinity, 0);
const isInf = (z) => !isFinite(z.re) || !isFinite(z.im);
const isZero = (z) => !isInf(z) && cabs(z) < 1e-12;

// 複素数を文字にする（polar: 100∠30.0° Ω、rect: (86.6 + j50.0) Ω、dc: 実数だけ）
function cstr(z, unit, form) {
  if (isInf(z)) return "∞";
  const mag = cabs(z);
  if (mag < 1e-12) return `0 ${unit}`;
  if (form === "dc") return fmt(z.re, unit);
  const [s, p] = prefixOf(Number(mag.toPrecision(3)));
  if (form === "polar") {
    const dg = (carg(z) * 180) / Math.PI;
    return `${(mag / s).toPrecision(3)}∠${Math.abs(dg) < 0.05 ? "0.0" : (dg < 0 ? "−" : "") + Math.abs(dg).toFixed(1)}° ${p}${unit}`;
  }
  const clean = (x) => (Math.abs(x) < mag * 1e-4 ? 0 : x / s);
  const re = clean(z.re), im = clean(z.im);
  if (im === 0) return `${re.toPrecision(3)} ${p}${unit}`;
  if (re === 0) return `${im < 0 ? "−" : ""}j${Math.abs(im).toPrecision(3)} ${p}${unit}`;
  return `(${re.toPrecision(3)} ${im < 0 ? "−" : "+"} j${Math.abs(im).toPrecision(3)}) ${p}${unit}`;
}

// 「Ż_{R1}」のように _{ } で書いたところを小さい添え字にして表示する
function Tx({ s }) {
  return s.split(/_\{([^}]*)\}/).map((t, k) => (k % 2 ? <sub key={k}>{t}</sub> : t));
}

function explain(elements, w) {
  const ac = w > 0;
  const fm = ac ? "polar" : "dc";
  const sZ = ac ? "Ż" : "R", sV = ac ? "V̇" : "V", sI = ac ? "İ" : "I";
  const srcs = elements.filter(isSource);
  if (srcs.length === 0) return { error: "電源を置くと、計算過程が表示されます。" };
  if (srcs.length > 1) return { error: "計算過程は、電源が1つの回路だけ表示できます。" };
  const src = srcs[0];
  const { nodeOf } = buildNodes(elements);
  const A = nodeOf(src.a), B = nodeOf(src.b);
  if (A === B) return { error: "電源の両はしが導線だけでつながっています（短絡）。" };

  // 各素子のインピーダンス（直流ではコイルは 0、コンデンサは ∞）
  const zOfElem = (e) => {
    const val = e.value * TYPES[e.type].scale;
    if (e.type === "resistor") return C(val);
    if (e.type === "inductor") return ac ? C(0, w * val) : C(0);
    if (e.type === "capacitor") return ac ? (val > 0 ? C(0, -1 / (w * val)) : INF) : INF;
    return null;
  };
  const passives = elements.filter((e) => !isShort(e) && !isSource(e));
  const sec1 = [];
  for (const e of passives) {
    const z = zOfElem(e);
    if (ac) {
      if (e.type === "resistor") sec1.push(`Ż_{${e.name}} = R = ${cstr(z, "Ω", "rect")}`);
      if (e.type === "inductor")
        sec1.push(`Ż_{${e.name}} = jωL = j × ${w.toPrecision(4)} × ${e.value}×10⁻³ = ${cstr(z, "Ω", "rect")}`);
      if (e.type === "capacitor")
        sec1.push(`Ż_{${e.name}} = −j / (ωC) = −j / (${w.toPrecision(4)} × ${e.value}×10⁻⁶) = ${cstr(z, "Ω", "rect")}`);
    } else {
      if (e.type === "resistor") sec1.push(`${e.name} = ${fmt(z.re, "Ω")}`);
      if (e.type === "inductor") sec1.push(`${e.name}：直流ではコイルはただの導線と同じ → 0 Ω`);
      if (e.type === "capacitor") sec1.push(`${e.name}：直流ではコンデンサに電流は流れ続けない → 開放（∞）`);
    }
  }

  // 直列・並列にまとめていく
  let edges = passives.map((e) => ({ a: nodeOf(e.a), b: nodeOf(e.b), x: { k: "e", e } }));
  const unused = [];
  const join = (k, x, y) => ({ k, parts: [...(x.k === k ? x.parts : [x]), ...(y.k === k ? y.parts : [y])] });
  for (let guard = 0; guard < 500; guard++) {
    const loops = edges.filter((ed) => ed.a === ed.b);
    if (loops.length) { unused.push(...loops); edges = edges.filter((ed) => ed.a !== ed.b); continue; }
    const deg = {};
    for (const ed of edges) { deg[ed.a] = (deg[ed.a] || 0) + 1; deg[ed.b] = (deg[ed.b] || 0) + 1; }
    const port = (n) => n === A || n === B;
    const dang = edges.filter((ed) => (!port(ed.a) && deg[ed.a] === 1) || (!port(ed.b) && deg[ed.b] === 1));
    if (dang.length) { unused.push(...dang); edges = edges.filter((ed) => !dang.includes(ed)); continue; }
    let done = false;
    for (let i = 0; i < edges.length && !done; i++) {
      for (let j = i + 1; j < edges.length && !done; j++) {
        const p = edges[i], q = edges[j];
        if ((p.a === q.a && p.b === q.b) || (p.a === q.b && p.b === q.a)) {
          edges = edges.filter((ed) => ed !== q);
          p.x = join("p", p.x, q.x);
          done = true;
        }
      }
    }
    if (done) continue;
    const mid = Object.keys(deg).map(Number).find((n) => !port(n) && deg[n] === 2);
    if (mid !== undefined) {
      const [p, q] = edges.filter((ed) => ed.a === mid || ed.b === mid);
      const pOther = p.a === mid ? p.b : p.a, qOther = q.a === mid ? q.b : q.a;
      edges = edges.filter((ed) => ed !== p && ed !== q);
      edges.push({ a: pOther, b: qOther, x: join("s", p.x, q.x) });
      continue;
    }
    break;
  }
  const leafNames = (x) => (x.k === "e" ? [x.e.name] : x.parts.flatMap(leafNames));
  const unusedNames = unused.flatMap((ed) => leafNames(ed.x));
  if (edges.length === 0) return { error: "電源の両はしの間に素子がつながっていません（回路が切れています）。", sec1 };
  if (edges.length > 1 || ![A, B].includes(edges[0].a) || ![A, B].includes(edges[0].b))
    return { error: "この回路は、直列と並列の組み合わせだけでは表せない形（ブリッジ回路など）なので、手計算の流れは表示できません。各素子の値は、節点解析という方法で正しく計算しています。", sec1 };
  const root = edges[0].x;

  // まとめた部分の名前（R1+L1、R2∥C1 など）とインピーダンス
  const label = (x, outer) => {
    if (x.k === "e") return x.e.name;
    const s = x.parts.map((y) => label(y, x.k)).join(x.k === "s" ? "+" : "∥");
    return outer && outer !== x.k ? `(${s})` : s;
  };
  const zMemo = new Map();
  const zOf = (x) => {
    if (zMemo.has(x)) return zMemo.get(x);
    let z;
    if (x.k === "e") z = zOfElem(x.e);
    else if (x.k === "s") {
      const zs = x.parts.map(zOf);
      z = zs.some(isInf) ? INF : zs.reduce(cadd, C(0));
    } else {
      const zs = x.parts.map(zOf).filter((v) => !isInf(v));
      if (zs.length === 0) z = INF;
      else if (zs.some(isZero)) z = C(0);
      else z = cdiv(C(1), zs.reduce((acc, v) => cadd(acc, cdiv(C(1), v)), C(0)));
    }
    zMemo.set(x, z);
    return z;
  };
  const zName = (x) => (!ac && x.k === "e" ? x.e.name : `${sZ}_{${label(x)}}`); // 直流の抵抗は R1 のようにそのまま

  // 小さいまとまりから順に、合成の式を書く
  const sec2 = [];
  const build = (x) => {
    if (x.k === "e") return;
    x.parts.forEach(build);
    const z = zOf(x);
    const names = x.parts.map(zName);
    if (x.k === "s") {
      sec2.push(`【直列】 ${zName(x)} = ${names.join(" + ")} = ${ac ? cstr(z, "Ω", "rect") + " = " + cstr(z, "Ω", "polar") : cstr(z, "Ω", "dc")}`);
    } else if (!ac && x.parts.length === 2 && !x.parts.some((y) => isInf(zOf(y)) || isZero(zOf(y)))) {
      sec2.push(`【並列】 ${zName(x)} = ${names[0]}×${names[1]} / (${names[0]} + ${names[1]})（和分の積） = ${cstr(z, "Ω", "dc")}`);
    } else {
      const y = isInf(z) ? C(0) : isZero(z) ? INF : cdiv(C(1), z);
      sec2.push(`【並列】 1/${zName(x)} = ${names.map((n) => "1/" + n).join(" + ")} = ${ac ? cstr(y, "S", "rect") : cstr(y, "S", "dc")} → ${zName(x)} = ${ac ? cstr(z, "Ω", "polar") : cstr(z, "Ω", "dc")}`);
    }
  };
  build(root);
  const Z = zOf(root);
  sec2.push(`合成${ac ? "インピーダンス" : "抵抗"}　${sZ} = ${ac ? cstr(Z, "Ω", "polar") : cstr(Z, "Ω", "dc")}`);

  // 電源の電流（電流源なら電圧）
  const ph = ac ? ((src.phase || 0) * Math.PI) / 180 : 0;
  const sv = C(src.value * Math.cos(ph), src.value * Math.sin(ph));
  const sec3 = [];
  let V, I;
  if (isCurSrc(src)) {
    if (isInf(Z)) return { error: "電流源の電流の通り道がありません（回路が切れています）。", sec1 };
    I = sv; V = cmul(Z, I);
    sec3.push(`電流源 ${src.name}：${sI} = ${cstr(I, "A", fm)}`);
    sec3.push(`${sV} = ${sZ} × ${sI} = ${ac ? `(${cstr(Z, "Ω", fm)}) × (${cstr(I, "A", fm)})` : `${cstr(Z, "Ω", fm)} × ${cstr(I, "A", fm)}`} = ${cstr(V, "V", fm)}`);
  } else {
    if (isZero(Z)) return { error: "電源が抵抗なしでつながっています（短絡）。", sec1 };
    V = sv; I = isInf(Z) ? C(0) : cdiv(V, Z);
    sec3.push(`電圧源 ${src.name}：${sV} = ${cstr(V, "V", fm)}`);
    sec3.push(isInf(Z)
      ? `${sZ} が ∞（開放）なので、電流は流れません：${sI} = 0 A`
      : `${sI} = ${sV} / ${sZ} = ${ac ? `(${cstr(V, "V", fm)}) / (${cstr(Z, "Ω", fm)})` : `${cstr(V, "V", fm)} / ${cstr(Z, "Ω", fm)}`} = ${cstr(I, "A", fm)}`);
  }

  // 各部分へ分ける（直列は電流が同じ、並列は電圧が同じ）
  const sec4 = [];
  const table = [];
  const mul = (a, b, ua, ub) => (ac ? `(${cstr(a, ua, fm)}) × (${cstr(b, ub, fm)})` : `${cstr(a, ua, fm)} × ${cstr(b, ub, fm)}`);
  const divs = (a, b, ua, ub) => (ac ? `(${cstr(a, ua, fm)}) / (${cstr(b, ub, fm)})` : `${cstr(a, ua, fm)} / ${cstr(b, ub, fm)}`);
  const dist = (x, Vx, Ix) => {
    if (x.k === "e") { table.push({ name: x.e.name, v: Vx, i: Ix }); return; }
    const parts = x.parts.map((y) => ({ y, z: zOf(y) }));
    if (x.k === "s") {
      sec4.push(`▶ ${label(x)}（直列）：どれにも同じ電流 ${sI} = ${cstr(Ix, "A", fm)} が流れる`);
      let rest = Vx;
      const res = parts.map(({ y, z }) => {
        if (isInf(z)) return { y, z, v: null };
        const v = cmul(z, Ix);
        rest = csub(rest, v);
        sec4.push(`　${sV}_{${label(y)}} = ${zName(y)} × ${sI} = ${mul(z, Ix, "Ω", "A")} = ${cstr(v, "V", fm)}`);
        return { y, z, v };
      });
      const opens = res.filter((r) => r.v === null);
      for (const r of opens) {
        r.v = cdiv(rest, C(opens.length));
        sec4.push(`　${sV}_{${label(r.y)}} = 残りの電圧 = ${cstr(r.v, "V", fm)}（開放なので電流は 0）`);
      }
      res.forEach((r) => dist(r.y, r.v, Ix));
    } else {
      sec4.push(`▶ ${label(x)}（並列）：どれにも同じ電圧 ${sV} = ${cstr(Vx, "V", fm)} がかかる`);
      let rest = Ix;
      const res = parts.map(({ y, z }) => {
        if (isInf(z)) {
          sec4.push(`　${sI}_{${label(y)}} = 0 A（開放なので流れない）`);
          return { y, i: C(0) };
        }
        if (isZero(z)) return { y, i: null };
        const i = cdiv(Vx, z);
        rest = csub(rest, i);
        sec4.push(`　${sI}_{${label(y)}} = ${sV} / ${zName(y)} = ${divs(Vx, z, "V", "Ω")} = ${cstr(i, "A", fm)}`);
        return { y, i };
      });
      const shorts = res.filter((r) => r.i === null);
      for (const r of shorts) {
        r.i = cdiv(rest, C(shorts.length));
        sec4.push(`　${sI}_{${label(r.y)}} = 残りの電流 = ${cstr(r.i, "A", fm)}（0 Ω なので電流が全部ここを通る）`);
      }
      res.forEach((r) => dist(r.y, Vx, r.i));
    }
  };
  dist(root, V, I);
  return { ac, sZ, sV, sI, sec1, sec2, sec3, sec4, table, unusedNames, src };
}

function CalcModal({ data, onClose, freq, w }) {
  const d = data;
  return (
    <div className="overlay" onClick={onClose}>
      <div className="modal calc" onClick={(ev) => ev.stopPropagation()}>
        <div className="modal-head">
          <div className="title">計算過程{d.ac ? "（交流・フェーザで計算）" : d.ac === false ? "（直流）" : ""}</div>
          <button onClick={onClose}>✕ 閉じる（Esc）</button>
        </div>
        {d.ac && (
          <div className="calc-sec">
            <h3>0. 条件</h3>
            <div className="calc-line">f = {freq} Hz　→　ω = 2πf = 2π × {freq} = {w.toPrecision(4)} rad/s</div>
          </div>
        )}
        {d.sec1 && d.sec1.length > 0 && (
          <div className="calc-sec">
            <h3>1. 各素子の{d.ac === false ? "抵抗" : "インピーダンス"}</h3>
            {d.sec1.map((s, k) => <div key={k} className="calc-line"><Tx s={s} /></div>)}
          </div>
        )}
        {d.error ? (
          <div className="calc-sec"><div className="error">{d.error}</div></div>
        ) : (
          <>
            {d.unusedNames.length > 0 && (
              <div className="calc-sec">
                <div className="muted">※ {d.unusedNames.join("、")} は、電流が流れない場所（行き止まり、または両はしが導線でつながっている）にあるので、計算に入りません。</div>
              </div>
            )}
            <div className="calc-sec">
              <h3>2. 直列・並列をまとめて{d.ac ? "合成インピーダンス" : "合成抵抗"}を求める</h3>
              {d.sec2.map((s, k) => <div key={k} className={k === d.sec2.length - 1 ? "calc-line ans" : "calc-line"}><Tx s={s} /></div>)}
              {d.ac && <div className="muted">足し算は a + jb の形、かけ算・わり算は A∠θ の形でやると楽です（かけ算は大きさをかけて角度をたす、わり算は大きさをわって角度をひく）。</div>}
            </div>
            <div className="calc-sec">
              <h3>3. 電源の{isCurSrc(d.src) ? "電圧" : "電流"}を求める</h3>
              {d.sec3.map((s, k) => <div key={k} className={k === d.sec3.length - 1 ? "calc-line ans" : "calc-line"}><Tx s={s} /></div>)}
            </div>
            <div className="calc-sec">
              <h3>4. 各素子の電圧・電流に分ける</h3>
              {d.sec4.map((s, k) => <div key={k} className={s.startsWith("▶") ? "calc-line sub" : "calc-line"}><Tx s={s} /></div>)}
            </div>
            <div className="calc-sec">
              <h3>5. まとめ</h3>
              <table className="calc-table">
                <thead><tr><th>素子</th><th>電圧 {d.sV}</th><th>電流 {d.sI}</th></tr></thead>
                <tbody>
                  {d.table.map((r) => (
                    <tr key={r.name}>
                      <td>{r.name}</td>
                      <td>{cstr(r.v, "V", d.ac ? "polar" : "dc")}</td>
                      <td>{cstr(r.i, "A", d.ac ? "polar" : "dc")}</td>
                    </tr>
                  ))}
                </tbody>
              </table>
              <div className="muted">向きは、電源の{isCurSrc(d.src) ? "電流が流れ出る側" : "＋側"}から回路を通って戻る向きを正としています。</div>
            </div>
          </>
        )}
      </div>
    </div>
  );
}

// ===== 回路の保存（ブラウザの localStorage に自動で保存する） =====
const SAVE_KEY = "circuit-save-v1";
function loadSaved() {
  try {
    const d = JSON.parse(localStorage.getItem(SAVE_KEY));
    return d && Array.isArray(d.elements) ? d : null;
  } catch {
    return null; // 保存データが読めないときは、まっさらな状態で始める
  }
}

// 盤面の見える範囲：回路のまわり（1マスの余白）だけを大きく表示する
// 盤面の縦横の比率（15:9）は変えずに、足りない方向を広げる
function fitView(elements, fit) {
  const full = { x0: 0, y0: 0, x1: COLS - 1, y1: ROWS - 1 };
  if (!fit || elements.length === 0) return full;
  const xs = elements.flatMap((e) => [e.a[0], e.b[0]]), ys = elements.flatMap((e) => [e.a[1], e.b[1]]);
  let x0 = Math.max(0, Math.min(...xs) - 1), x1 = Math.min(COLS - 1, Math.max(...xs) + 1);
  let y0 = Math.max(0, Math.min(...ys) - 1), y1 = Math.min(ROWS - 1, Math.max(...ys) + 1);
  const ratio = (COLS - 1) / (ROWS - 1);
  const grow = (lo, hi, want, max) => { // lo〜hi を幅 want に広げる（0〜max の中におさめる）
    let a = lo - (want - (hi - lo)) / 2, b = a + want;
    if (a < 0) { b -= a; a = 0; }
    if (b > max) { a -= b - max; b = max; }
    return [Math.max(0, a), Math.min(max, b)];
  };
  if ((x1 - x0) / (y1 - y0) < ratio) [x0, x1] = grow(x0, x1, (y1 - y0) * ratio, COLS - 1);
  else [y0, y1] = grow(y0, y1, (x1 - x0) / ratio, ROWS - 1);
  return { x0, y0, x1, y1 };
}

// 右側の欄（見出しをクリックすると、たたんだり広げたりできる）
function Panel({ id, title, folded, setFolded, className = "", children }) {
  const closed = !!folded[id];
  return (
    <section className={className}>
      <div className="h fold" onClick={() => setFolded((f) => ({ ...f, [id]: !closed }))}>
        <span className="tri">{closed ? "▶" : "▼"}</span>{title}
      </div>
      {!closed && children}
    </section>
  );
}

// ===== アプリ本体 =====
export default function App() {
  const [saved] = useState(loadSaved); // 前回保存した回路と設定（なければ null）
  const [mode, setMode] = useState(saved?.mode === "ac" ? "ac" : "dc");
  const [freq, setFreq] = useState(saved?.freq > 0 ? saved.freq : 50);
  const [freqText, setFreqText] = useState(saved?.freqText ?? "50");
  const [form, setForm] = useState(saved?.form ?? "polar");
  // フェーザ図に出す量（電圧・電流・インピーダンス・アドミタンス・リアクタンス）
  const [show, setShow] = useState(saved?.show ?? { v: true, i: true, z: false, y: false, x: false });
  const [elements, setElements] = useState(saved?.elements ?? []);
  const [folded, setFolded] = useState(saved?.folded ?? {}); // たたんでいる欄
  const fold = { folded, setFolded }; // Panel に渡す
  const [tool, setTool] = useState("wire"); // 最初は導線
  const [pending, setPending] = useState(null); // 1点目にクリックした点
  const [hover, setHover] = useState(null);
  const [selectedId, setSelectedId] = useState(null);
  const [running, setRunning] = useState(false);
  const [speed, setSpeed] = useState(saved?.mode === "ac" ? 0 : 1); // 交流は「ゆっくり」から
  const [results, setResults] = useState({});
  const [error, setError] = useState(null);
  const [time, setTime] = useState(0);
  const [history, setHistory] = useState([]);
  const [flows, setFlows] = useState({ list: [], els: null }); // 電流の流れ（動く点）と、計算に使った回路
  const [peak, setPeak] = useState(0);
  const [notice, setNotice] = useState(null); // 置けなかったときのお知らせ
  const [fit, setFit] = useState(saved?.fit ?? true); // 回路のまわりだけを大きく表示する
  // 使い方の説明：初めて開いたときだけ自動で表示する
  const [showHelp, setShowHelp] = useState(() => {
    try { return !localStorage.getItem("circuit-help-seen"); } catch { return true; }
  });
  const [showCalc, setShowCalc] = useState(false); // 計算過程の画面
  const closeHelp = () => {
    setShowHelp(false);
    try { localStorage.setItem("circuit-help-seen", "1"); } catch { /* 保存できなくても動作には影響なし */ }
  };

  const sim = useRef({ t: 0, vPrev: {}, iPrev: {} });
  const phase = useRef({}); // 動く点の位置
  const peakRef = useRef(0); // これまでで一番大きい電流（点の速さの基準）
  const nextId = useRef(saved ? Math.max(0, ...saved.elements.map((e) => e.id)) + 1 : 1);
  const counters = useRef(saved?.counters ?? {}); // R1, R2… の番号
  // 回路や設定が変わるたびに自動で保存する（閉じても次に開いたとき続きから使える）
  useEffect(() => {
    try {
      localStorage.setItem(SAVE_KEY, JSON.stringify({
        elements, mode, freq, freqText, form, show, folded, fit, counters: counters.current,
      }));
    } catch { /* 保存できなくても動作には影響なし */ }
  }, [elements, mode, freq, freqText, form, show, folded, fit]);
  const live = useRef({ elements, selectedId, mode, freq });
  useEffect(() => {
    live.current = { elements, selectedId, mode, freq };
  }, [elements, selectedId, mode, freq]);

  // 定常状態（直流：合成抵抗用 / 交流：フェーザ）は回路が変わるたびに計算
  const w = mode === "ac" ? 2 * Math.PI * freq : 0;
  const steady = useMemo(() => steadyState(elements, w), [elements, w]);

  // 再生中は毎フレーム、瞬時値を計算する
  useEffect(() => {
    if (!running) return;
    let raf;
    const loop = () => {
      const { elements: els, selectedId: sel, mode: md, freq: f } = live.current;
      const nodes = buildNodes(els);
      let out = { results: {}, error: null };
      for (let k = 0; k < SPEEDS[speed].steps; k++) {
        out = step(els, nodes, sim.current, md, f);
        if (out.error && out.error.startsWith("計算できません")) break;
      }
      setResults(out.results);
      setError(out.error);

      // 電流の流れ（導線＋素子）を計算して、点を動かす
      const fl = wireFlows(els, out.results);
      for (const e of els) {
        if (isShort(e)) continue;
        const r = out.results[e.id];
        if (!r || r.i === null || !isFinite(r.i)) continue;
        fl.push({ id: `e${e.id}`, eid: e.id, u: e.a, v: e.b, i: isSource(e) ? -r.i : r.i });
      }
      const imax = Math.max(0, ...fl.map((x) => Math.abs(x.i)));
      peakRef.current = Math.max(peakRef.current, imax);
      const pk = peakRef.current;
      for (const x of fl) {
        const prev = phase.current[x.id] || 0;
        x.ph = pk > 0 ? prev + (x.i / pk) * DOT_SPEED : prev;
        phase.current[x.id] = x.ph % (DOT_GAP * 1000);
      }
      setFlows({ list: fl, els });
      setPeak(pk);
      setTime(sim.current.t);
      if (sel && out.results[sel]) {
        const r = out.results[sel];
        setHistory((h) => [...h, { t: sim.current.t, v: r.v, i: r.i }].slice(-HISTORY));
      }
      raf = requestAnimationFrame(loop);
    };
    raf = requestAnimationFrame(loop);
    return () => cancelAnimationFrame(raf);
  }, [running, speed]);

  const reset = () => {
    sim.current = { t: 0, vPrev: {}, iPrev: {} };
    setResults({});
    setTime(0);
    setHistory([]);
    setError(null);
    setFlows({ list: [], els: null });
    setPeak(0);
    phase.current = {};
    peakRef.current = 0;
  };

  const changeMode = (m) => {
    if (m === mode) return;
    setMode(m);
    setSpeed(m === "ac" ? 0 : 1); // 交流は最初から「ゆっくり」
    reset();
  };

  const clickPoint = (p) => {
    if (tool === "select" || tool === "delete") return;
    if (!pending) return setPending(p);
    p = snap(pending, p);
    if (pending[0] === p[0] && pending[1] === p[1]) return setPending(null);
    // ほかの素子と重ねて置くことはできない（導線の上なら置ける）
    if (overlapsPart(elements, pending, p)) {
      setNotice("ほかの素子と重なるので置けません。導線の上か、何もないところに置いてください");
      setPending(null);
      return;
    }
    const cur = tool === "isource"; // 電流源
    const type = cur ? "source" : tool;
    const t = TYPES[type];
    const short = cur ? "J" : t.short;
    // 素子を長く引いたときは、両はしを普通の導線にする（あとからその導線の上にも素子を置ける）
    const { core, leads } = tool === "wire" ? { core: [pending, p], leads: [] } : splitLeads(pending, p);
    const e = {
      id: 0, // 置けると決まってから番号を付ける
      type,
      kind: cur ? "I" : "V",
      a: core[0],
      b: core[1],
      value: cur ? 1 : t.def,
      phase: 0,
      name: "",
    };
    const wires = leads.map(([a, b]) => ({ id: 0, type: "wire", a, b, value: 0, name: "導線" }));
    // 素子を導線の上に置いたら、重なった導線を取り除いて組み込む
    const base = tool === "wire" ? elements : cutWires(elements, pending, p, () => nextId.current++);
    // 回路は1つだけ：今ある回路とつながらない置き方はしない
    if (elements.length > 0 && countCircuits([...base, ...wires, e]) > countCircuits(elements)) {
      setNotice("回路は1つだけ作れます。今ある回路のどこかにつながるように置いてください");
      setPending(null);
      return;
    }
    counters.current[short] = (counters.current[short] || 0) + 1;
    e.id = nextId.current++;
    e.name = tool === "wire" ? "導線" : `${short}${counters.current[short]}`;
    for (const w of wires) w.id = nextId.current++;
    setElements([...base, ...wires, e]);
    setNotice(null);
    setPending(null); // 1本置いたら終わり（次は改めて1点目から）
  };

  const clickElement = (e) => {
    if (tool === "delete") {
      setElements((els) => els.filter((x) => x.id !== e.id));
      if (selectedId === e.id) setSelectedId(null);
    } else if (tool === "select") {
      setSelectedId(e.id);
      setHistory([]);
    }
  };

  const update = (id, patch) =>
    setElements((els) => els.map((e) => (e.id === id ? { ...e, ...patch } : e)));

  const chooseTool = (id) => {
    setTool(id);
    setPending(null);
  };

  // ===== キーボード操作 =====
  // R=抵抗、C=コンデンサ、L=コイル など：道具の切り替え
  // 矢印キー：カーソル（オレンジの丸）を動かす ／ Enter：その点で設置開始・設置終了
  const keyHandler = useRef(null);
  useEffect(() => {
    keyHandler.current = (ev) => {
      const tag = ev.target.tagName;
      if (tag === "INPUT" || tag === "SELECT" || tag === "TEXTAREA") return; // 数値の入力中は無視
      if (ev.ctrlKey || ev.metaKey || ev.altKey) return;
      if (showCalc) { // 計算過程を開いている間は、Esc と K で閉じるだけ
        if (ev.code === "Escape" || ev.code === "KeyK") setShowCalc(false);
        return;
      }
      if (showHelp) { // 説明を開いている間は、Esc と H で閉じるだけ
        if (ev.code === "Escape" || ev.code === "KeyH") closeHelp();
        return;
      }
      if (ev.code === "KeyH") { setShowHelp(true); return; }
      if (ev.code === "KeyK") { setShowCalc(true); return; }
      if (ev.code === "Escape") { setPending(null); setTool("wire"); return; }

      const dirs = { ArrowUp: [0, -1], ArrowDown: [0, 1], ArrowLeft: [-1, 0], ArrowRight: [1, 0] };
      if (dirs[ev.code]) {
        ev.preventDefault(); // 画面がスクロールしないようにする
        const [dx, dy] = dirs[ev.code];
        const base = hover || pending || [Math.floor(COLS / 2), Math.floor(ROWS / 2)];
        setHover([
          Math.min(COLS - 1, Math.max(0, base[0] + dx)),
          Math.min(ROWS - 1, Math.max(0, base[1] + dy)),
        ]);
        return;
      }
      if (ev.code === "Enter" || ev.code === "NumpadEnter") {
        ev.preventDefault(); // ボタンが押されたままにならないようにする
        if (hover && tool !== "select" && tool !== "delete") clickPoint(hover);
        return;
      }

      const keys = {
        KeyW: "wire", KeyR: "resistor", KeyC: "capacitor", KeyL: "inductor",
        KeyE: "source", KeyI: "isource", KeyS: "select", KeyD: "delete",
      };
      const t = keys[ev.code];
      if (t) { ev.preventDefault(); setTool(t); setPending(null); }
    };
  });
  useEffect(() => {
    const onKey = (ev) => keyHandler.current && keyHandler.current(ev);
    window.addEventListener("keydown", onKey);
    return () => window.removeEventListener("keydown", onKey);
  }, []);

  const tools = [
    { id: "select", label: "選択", key: "S" },
    { id: "wire", label: "導線", key: "W" },
    { id: "resistor", label: "抵抗", key: "R" },
    { id: "capacitor", label: "コンデンサ", key: "C" },
    { id: "inductor", label: "コイル", key: "L" },
    { id: "source", label: MODES[mode].sourceLabel, key: "E" },
    { id: "isource", label: MODES[mode].curLabel, key: "I" },
    { id: "delete", label: "削除", key: "D" },
  ];

  const selected = elements.find((e) => e.id === selectedId);
  const view = fitView(elements, fit); // 盤面の見える範囲
  // 最後に計算したときから回路が変わっていたら、古い計算結果（動く点・矢印・表）は出さない
  const fresh = flows.els === elements;
  const placing = tool !== "select" && tool !== "delete";
  const parts = elements.filter((e) => e.type !== "wire");
  // リアクタンス（交流）：コンデンサは X_C = 1/(ωC)、コイルは X_L = ωL
  const reactive = parts.filter((e) => e.type === "capacitor" || e.type === "inductor");
  const reactance = (e) => {
    const v = e.value * TYPES[e.type].scale;
    return e.type === "capacitor" ? 1 / (w * v) : w * v;
  };
  // フェーザから瞬時値の式「√2|X| sin(ωt + θ)」を作る
  const wave = (z, unit) => {
    if (!z) return "-";
    const mag = Math.SQRT2 * cabs(z);
    if (mag < 1e-12) return `0 ${unit}`;
    const [sc, p] = prefixOf(Number(mag.toPrecision(3)));
    const deg = (carg(z) * 180) / Math.PI;
    return `${(mag / sc).toPrecision(3)} sin(${w.toPrecision(4)}t ${deg < 0 ? "−" : "+"} ${Math.abs(deg).toFixed(1)}°) ${p}${unit}`;
  };
  const toolLabel = (id) => tools.find((t) => t.id === id)?.label;
  const srcLabel = (e) => (isCurSrc(e) ? MODES[mode].curLabel : MODES[mode].sourceLabel);
  const mc = MODES[mode].color;

  // 合成抵抗・合成インピーダンス・合成アドミタンス（電源が1つのとき）
  let total = null;
  let totalMsg = null;
  if (steady.shorted.length > 0 && steady.sources.length + steady.shorted.length === 1) {
    total = { Z: C(0), Y: C(Infinity), short: true };
  } else if (steady.sources.length + steady.shorted.length === 0) totalMsg = "電源を置くと表示されます";
  else if (steady.shorted.length > 0) totalMsg = "電源がショートしているため、合成値は表示できません";
  else if (steady.sources.length > 1) totalMsg = "電源が2つ以上あるため、合成値は表示できません";
  else if (steady.openI) totalMsg = "電流源の電流の通り道がありません（回路が切れています）";
  else if (steady.error) totalMsg = "計算できません";
  else {
    const r = steady.results[steady.sources[0].id] || { v: C(0), i: C(0) };
    const open = cabs(r.i) < 1e-10 * Math.max(1, cabs(r.v));
    total = {
      open,
      Z: open ? C(Infinity) : cdiv(r.v, r.i),
      Y: open ? C(0) : cdiv(r.i, r.v),
    };
  }

  return (
    <div className="app" style={{ "--mode": mc }}>
      <style>{CSS}</style>
      <header>
        <div className="title">Circuit Simulator</div>
        <div className="modes">
          {Object.entries(MODES).map(([id, m]) => (
            <button key={id} className={mode === id ? "mode on" : "mode"}
              style={mode === id ? { background: m.color, borderColor: m.color } : null}
              onClick={() => changeMode(id)}>
              {m.label}
            </button>
          ))}
        </div>
        <button className="help-btn" onClick={() => setShowCalc(true)}>📝 計算過程<span className="kbd">K</span></button>
        <button onClick={() => setShowHelp(true)}>？ 使い方<span className="kbd">H</span></button>
      </header>
      {showHelp && <HelpModal onClose={closeHelp} />}
      {showCalc && <CalcModal data={explain(elements, w)} onClose={() => setShowCalc(false)} freq={freq} w={w} />}

      <div className="bar">
        <div className="tools">
          {tools.map((t) => (
            <button key={t.id} className={tool === t.id ? "on" : ""} onClick={() => chooseTool(t.id)}>
              {t.label}<span className="kbd">{t.key}</span>
            </button>
          ))}
        </div>
        <div className="tools">
          <button className="play" onClick={() => setRunning(!running)}>
            {running ? "⏸ 停止" : "▶ 再生"}
          </button>
          <button onClick={reset}>⟲ リセット</button>
          <select value={speed} onChange={(e) => setSpeed(Number(e.target.value))}>
            {SPEEDS.map((s, i) => <option key={i} value={i}>{s.label}</option>)}
          </select>
          <span className="time">時間 {fmt(time, "s")}</span>
          <button onClick={() => {
            if (elements.length > 0 && !window.confirm("回路をすべて消しますか？（保存されている回路も消えます）")) return;
            setElements([]); setSelectedId(null); reset();
            counters.current = {}; // 番号も R1 からやり直す
          }}>全消去</button>
        </div>
      </div>

      <div className="hint">
        {placing
          ? pending
            ? "2点目をクリックかEnter（縦か横にまっすぐ置かれます。同じ点でもう一度押すとキャンセル）"
            : `点をクリックかEnterで「${toolLabel(tool)}」の始まりを決めてください${tool === "source" ? "（1点目が＋側）" : tool === "isource" ? "（1点目の側へ電流が流れ出ます）" : ""}　※矢印キーでも点を動かせます`
          : tool === "select"
            ? "素子をクリックすると値の変更やグラフ表示ができます"
            : "消したい素子をクリックしてください"}
        {error && <span className="error">　⚠ {error}</span>}
        {notice && <span className="error">　⚠ {notice}</span>}
        {countCircuits(elements) > 1 && (
          <span className="error">　⚠ 回路が2つ以上に分かれています。つなげるか、いらないほうを消してください</span>
        )}
      </div>

      <main>
        <div>
          <div className="board-head">
            <div className="badge">{mode === "dc" ? "直流回路" : `交流回路　${freq} Hz`}</div>
            <button className="mini-btn" onClick={() => setFit(!fit)}>
              {fit ? "🔍 盤面全体を表示" : "🔍 回路に合わせて拡大"}
            </button>
          </div>
          <svg viewBox={`${view.x0 * GRID} ${view.y0 * GRID} ${(view.x1 - view.x0) * GRID + 40} ${(view.y1 - view.y0) * GRID + 40}`} className="board"
            onMouseLeave={() => setHover(null)}>
            <g transform="translate(20,20)">
              {Array.from({ length: COLS * ROWS }, (_, k) => (
                <circle key={k} cx={(k % COLS) * GRID} cy={Math.floor(k / COLS) * GRID} r={1.8} fill="#3a4050" />
              ))}
              {elements.map((e) => (
                <ElementView key={e.id} e={e} mode={mode}
                  selected={e.id === selectedId}
                  hot={tool === "delete"}
                  onClick={placing ? null : () => clickElement(e)} />
              ))}
              <FlowDots flows={fresh ? flows.list : []} peak={peak} />
              <CurrentArrows elements={elements} results={fresh ? results : {}} peak={peak} />
              {placing && hover && (
                <circle cx={(pending ? snap(pending, hover) : hover)[0] * GRID}
                  cy={(pending ? snap(pending, hover) : hover)[1] * GRID}
                  r={8} fill="none" stroke="#ffb02e" strokeWidth={2} pointerEvents="none" />
              )}
              {pending && hover && (
                <line x1={pending[0] * GRID} y1={pending[1] * GRID} x2={snap(pending, hover)[0] * GRID} y2={snap(pending, hover)[1] * GRID}
                  stroke="#ffb02e" strokeDasharray="5 4" strokeWidth={2} />
              )}
              {pending && <circle cx={pending[0] * GRID} cy={pending[1] * GRID} r={6} fill="#ffb02e" />}
              {placing && Array.from({ length: COLS * ROWS }, (_, k) => {
                const p = [k % COLS, Math.floor(k / COLS)];
                return (
                  <circle key={"h" + k} cx={p[0] * GRID} cy={p[1] * GRID} r={GRID / 2} fill="transparent"
                    style={{ cursor: "crosshair" }}
                    onMouseEnter={() => setHover(p)}
                    onClick={() => clickPoint(p)} />
                );
              })}
            </g>
          </svg>
        </div>

        <aside>
          {/* 交流の条件 */}
          {mode === "ac" && (
            <Panel id="ac" title="交流の条件" className="total" {...fold}>
              <div className="row">
                <label>
                  周波数 f
                  <input type="number" min="0.1" step="any" value={freqText} className="short"
                    onChange={(ev) => {
                      setFreqText(ev.target.value);
                      const v = Number(ev.target.value);
                      if (v > 0) setFreq(v);
                    }} />
                  Hz
                </label>
                <span>ω = 2πf = <b>{(2 * Math.PI * freq).toPrecision(4)}</b> rad/s</span>
                <span className="muted">T = 1/f = {fmt(1 / freq, "s")}</span>
              </div>
              {elements.filter(isSource).length > 0 && (
                <table className="src">
                  <thead>
                    <tr><th>電源</th><th>種類</th><th>実効値</th><th>初期位相 θ</th><th>瞬時値の式</th></tr>
                  </thead>
                  <tbody>
                    {elements.filter(isSource).map((e) => (
                      <tr key={e.id}>
                        <td>{e.name}</td>
                        <td>
                          <select value={e.kind || "V"} onChange={(ev) => update(e.id, { kind: ev.target.value })}>
                            <option value="V">電圧源</option>
                            <option value="I">電流源</option>
                          </select>
                        </td>
                        <td>
                          <input type="number" min="0" step="any" value={e.value}
                            onChange={(ev) => update(e.id, { value: Number(ev.target.value) })} /> {isCurSrc(e) ? "A" : "V"}
                        </td>
                        <td>
                          <input type="number" step="any" value={e.phase || 0}
                            onChange={(ev) => update(e.id, { phase: Number(ev.target.value) })} /> °
                        </td>
                        <td className="formula">
                          {isCurSrc(e) ? "j" : "e"} = {(Math.SQRT2 * e.value).toPrecision(3)} sin({(2 * Math.PI * freq).toPrecision(4)}t
                          {(e.phase || 0) < 0 ? " − " : " + "}{Math.abs(e.phase || 0)}°) {isCurSrc(e) ? "A" : "V"}
                        </td>
                      </tr>
                    ))}
                  </tbody>
                </table>
              )}
            </Panel>
          )}

          {/* 回路全体 */}
          <Panel id="total" title="回路全体（電源から見た値）" className="total" {...fold}>
            {mode === "ac" && (
              <label className="small">
                表示形式
                <select value={form} onChange={(e) => setForm(e.target.value)}>
                  {FORMS.map((f) => <option key={f.id} value={f.id}>{f.label}</option>)}
                </select>
              </label>
            )}
            {total ? (
              mode === "dc" ? (
                <div className="big">
                  合成抵抗 R = {total.short ? "0 Ω（短絡）" : total.open ? "∞（開放：電流が流れ続けない）" : fmt(total.Z.re, "Ω")} {total.open && parts.some((e) => e.type === "capacitor") && <div className="muted">直流ではコンデンサは電流を通しません。再生した直後は充電の電流が流れますが、充電が終わると電流は 0 になります。交流（AC）に切り替えると、インピーダンスとして計算できます。</div>}
                </div>
              ) : (
                <>
                  <div className="big">合成インピーダンス Ż = {total.short ? "0 Ω（短絡）" : <Cx z={total.Z} unit="Ω" form={form} />}</div>
                  <div className="big">合成アドミタンス Ẏ = {total.short ? "∞（短絡）" : <Cx z={total.Y} unit="S" form={form} plain />}</div>
                </>
              )
            ) : (
              <div className="muted">{totalMsg}</div>
            )}
            {total && total.short && (
              <div className="error">⚠ 電源の＋と−が抵抗なしでつながっています。実際の回路では電流が非常に大きくなり危険です。</div>
            )}
            {total && !total.short && (
              <button className="mini-btn calc-btn" onClick={() => setShowCalc(true)}>📝 計算過程を見る（K）</button>
            )}
          </Panel>

          {/* 各素子のリアクタンス（交流で、コンデンサかコイルがあるときだけ） */}
          {mode === "ac" && reactive.length > 0 && (
            <Panel id="react" title="各素子のリアクタンス" {...fold}>
              {reactive.map((e) => (
                  <div key={e.id} className={e.id === selectedId ? "react sel" : "react"}>
                    <div>
                      {e.name}（{TYPES[e.type].label} {e.value} {TYPES[e.type].unit}）：
                      {e.type === "capacitor" ? "容量性リアクタンス" : "誘導性リアクタンス"}{" "}
                      <b>X<sub>{e.type === "capacitor" ? "C" : "L"}</sub> = {fmt(reactance(e), "Ω")}</b>
                    </div>
                    <div className="formula muted">
                      {e.type === "capacitor"
                        ? `X_C = 1/(ωC) = 1 / (${w.toPrecision(4)} × ${e.value}×10⁻⁶) = ${fmt(reactance(e), "Ω")}`
                        : `X_L = ωL = ${w.toPrecision(4)} × ${e.value}×10⁻³ = ${fmt(reactance(e), "Ω")}`}
                    </div>
                  </div>
              ))}
            </Panel>
          )}

          {/* フェーザ図と波形（交流のみ） */}
          {mode === "ac" && (() => {
            const target = (selected && selected.type !== "wire" ? selected : null) || elements.find(isSource);
            const r = target && steady.results[target.id];
            if (!r) return null; // 電源がまだないときは出さない
            const d = r.i && cabs(r.i) > 1e-15 && cabs(r.v) > 1e-15 ? phaseDiff(r.i, r.v) : null;
            // インピーダンス：電源なら回路全体の合成インピーダンス、素子ならその素子の値
            const zT = isSource(target)
              ? (total && !total.short && !total.open ? total.Z : null)
              : r.z;
            const yT = zT && cabs(zT) > 1e-15 ? cdiv(C(1), zT) : null;
            // リアクタンス：電源なら回路のすべてのコイル・コンデンサ、素子ならその素子だけ
            const xs = (isSource(target) ? reactive : reactive.filter((e) => e.id === target.id))
              .map((e) => ({ e, X: reactance(e) }))
              .filter((x) => isFinite(x.X) && x.X > 0);
            // Ż とリアクタンスは同じ Ω なので、同じ縮尺で描く（長さを比べられる）
            const ohms = [...(show.z && zT ? [cabs(zT)] : []), ...(show.x ? xs.map((x) => x.X) : [])];
            const ohmMax = Math.max(1e-15, ...ohms);
            const ohmLen = (m) => Math.max(16, (92 * m) / ohmMax);
            const items = [];
            if (show.v) items.push({ z: r.v, color: COL_V, label: "V", arcR: 34, L: 105, side: 1 });
            if (show.i) items.push({ z: r.i, color: COL_I, label: "I", arcR: 52, L: show.y ? 58 : 70, side: -1 });
            if (show.z && zT) items.push({ z: zT, color: COL_Z, label: "Z", arcR: 70, L: ohmLen(cabs(zT)), side: 1 });
            if (show.y && yT) items.push({ z: yT, color: COL_Y, label: "Y", arcR: 88, L: 80, side: -1 });
            if (show.x) xs.forEach(({ e, X }, k) => items.push({
              z: e.type === "inductor" ? C(0, X) : C(0, -X),
              color: e.type === "inductor" ? COL_XL : COL_XC,
              label: <>X<tspan fontSize={11} dy={4}>{e.name}</tspan></>,
              L: ohmLen(X), side: k % 2 === 0 ? 1 : -1,
            }));
            const checks = [
              ["v", "電圧 V̇", COL_V], ["i", "電流 İ", COL_I], ["z", "インピーダンス Ż", COL_Z],
              ["y", "アドミタンス Ẏ", COL_Y], ["x", "リアクタンス", COL_XL],
            ];
            return (
              <Panel id="phasor" {...fold}
                title={`フェーザ図と波形：${target.name}（${isSource(target) ? srcLabel(target) : TYPES[target.type].label}）`}>
                <div className="formula" style={{ color: COL_V }}>V̇ = <Cx z={r.v} unit="V" form="polar" />　v = {wave(r.v, "V")}</div>
                <div className="formula" style={{ color: COL_I }}>İ = <Cx z={r.i} unit="A" form="polar" />　i = {wave(r.i, "A")}</div>
                {d !== null && (
                  <div className="phase-note">
                    {Math.abs(d) < 0.5
                      ? "電流 i と電圧 v は同相（位相差 0°）"
                      : `電流 i の位相は、電圧 v の位相より ${Math.abs(d).toFixed(1)}° だけ${d > 0 ? "進んでいる" : "遅れている"}`}
                  </div>
                )}
                <div className="checks">
                  {checks.map(([k, label, col]) => (
                    <label key={k} style={{ color: col }}>
                      <input type="checkbox" checked={show[k]}
                        onChange={(ev) => setShow({ ...show, [k]: ev.target.checked })} />
                      {label}
                    </label>
                  ))}
                </div>
                {show.z && (
                  <div className="formula" style={{ color: COL_Z }}>
                    Ż = {zT ? <Cx z={zT} unit="Ω" form="polar" /> : "-（電源が1つで、回路がつながっているときに表示）"}
                    {isSource(target) && zT ? "（回路全体）" : ""}
                  </div>
                )}
                {show.y && (
                  <div className="formula" style={{ color: COL_Y }}>
                    Ẏ = {yT ? <Cx z={yT} unit="S" form="polar" plain /> : "-"}
                    {isSource(target) && yT ? "（回路全体）" : ""}
                  </div>
                )}
                {show.x && (xs.length === 0
                  ? <div className="formula muted">リアクタンス：コイル・コンデンサがありません</div>
                  : xs.map(({ e, X }) => (
                    <div key={e.id} className="formula" style={{ color: e.type === "inductor" ? COL_XL : COL_XC }}>
                      {e.name}：{e.type === "inductor" ? `jX_L = j${fmt(X, "Ω")}（+90°）` : `−jX_C = −j${fmt(X, "Ω")}（−90°）`}
                    </div>
                  )))}
                <PhasorDiagram items={items} />
                <WaveChart v={r.v} i={r.i} />
                <div className="muted">
                  {selected ? "" : "素子を「選択」でクリックすると、その素子の図に切り替わります。"}
                  矢印と波の大きさは、量の種類ごとに見やすい大きさにそろえています（長さを比べられるのは同じ種類どうし。Ż とリアクタンスは同じ Ω なので比べられます）。
                </div>
              </Panel>
            );
          })()}

          {/* 選択中の素子（「選択」でクリックしたときだけ） */}
          {selected && selected.type !== "wire" && (
            <Panel id="sel" title={`選択中の素子：${selected.name}`} {...fold}>
                <div className="name">
                  {selected.name}（{isSource(selected) ? srcLabel(selected) : TYPES[selected.type].label}）
                  <button className="mini-btn" onClick={() => setSelectedId(null)}>✕ 選択をやめる</button>
                </div>
                {isSource(selected) && (
                  <label>
                    種類
                    <select value={selected.kind || "V"} onChange={(ev) => update(selected.id, { kind: ev.target.value })}>
                      <option value="V">電圧源（電圧を決める）</option>
                      <option value="I">電流源（電流を決める）</option>
                    </select>
                  </label>
                )}
                <label>
                  {isCurSrc(selected) ? "電流" : isSource(selected) ? "電圧" : "値"}
                  <input type="number" min="0" step="any" value={selected.value}
                    onChange={(ev) => update(selected.id, { value: Number(ev.target.value) })} />
                  {isCurSrc(selected)
                    ? (mode === "ac" ? "A（実効値）" : "A")
                    : isSource(selected) && mode === "ac" ? "V（実効値）" : TYPES[selected.type].unit}
                </label>
                {isSource(selected) && mode === "ac" && (
                  <label>
                    初期位相
                    <input type="number" step="any" value={selected.phase || 0}
                      onChange={(ev) => update(selected.id, { phase: Number(ev.target.value) })} />
                    °
                  </label>
                )}
                {mode === "ac" && steady.results[selected.id] && (
                  <>
                    <table className="kv">
                      <tbody>
                        <tr><th>電圧 V̇</th><td><Cx z={steady.results[selected.id].v} unit="V" form={form} /></td></tr>
                        <tr><th>電流 İ</th><td><Cx z={steady.results[selected.id].i} unit="A" form={form} /></td></tr>
                        <tr><th>瞬時値 v</th><td className="formula">{wave(steady.results[selected.id].v, "V")}</td></tr>
                        <tr><th>瞬時値 i</th><td className="formula">{wave(steady.results[selected.id].i, "A")}</td></tr>
                        {(selected.type === "capacitor" || selected.type === "inductor") && (
                          <tr>
                            <th>{selected.type === "capacitor" ? "容量性リアクタンス" : "誘導性リアクタンス"} X<sub>{selected.type === "capacitor" ? "C" : "L"}</sub></th>
                            <td>{fmt(reactance(selected), "Ω")}</td>
                          </tr>
                        )}
                        {steady.results[selected.id].z && (
                          <>
                            <tr><th>インピーダンス Ż</th><td><Cx z={steady.results[selected.id].z} unit="Ω" form={form} /></td></tr>
                            <tr><th>アドミタンス Ẏ</th><td><Cx z={cdiv(C(1), steady.results[selected.id].z)} unit="S" form={form} plain /></td></tr>
                          </>
                        )}
                      </tbody>
                    </table>
                  </>
                )}
                <Graph data={history} />
            </Panel>
          )}

          {/* 各素子の一覧 */}
          <Panel id="list" title="各素子の値" {...fold}>
            {mode === "dc" ? (
              <>
                <table>
                  <thead>
                    <tr><th>素子</th><th>電圧</th><th>電流</th></tr>
                  </thead>
                  <tbody>
                    {parts.map((e) => {
                      const d = describe(e, fresh ? results[e.id] : null);
                      return (
                        <tr key={e.id} className={e.id === selectedId ? "sel" : ""}>
                          <td>{e.name}</td>
                          <td>{d.v}</td>
                          <td>{d.i}</td>
                        </tr>
                      );
                    })}
                  </tbody>
                </table>
                <div className="muted">
                  再生中の「今この瞬間」の値です。矢印は実際に電流が流れている向き、「◯が＋」は電位が高い側です。
                </div>
              </>
            ) : (
              <>
                <table>
                  <thead>
                    <tr><th>素子</th><th>電圧 V̇</th><th>電流 İ</th><th>インピーダンス Ż</th></tr>
                  </thead>
                  <tbody>
                    {parts.map((e) => {
                      const r = steady.results[e.id];
                      return (
                        <tr key={e.id} className={e.id === selectedId ? "sel" : ""}>
                          <td>{e.name}</td>
                          <td>{r ? <Cx z={r.v} unit="V" form={form} /> : "-"}</td>
                          <td>{r ? <Cx z={r.i} unit="A" form={form} /> : "-"}</td>
                          <td>{r && r.z ? <Cx z={r.z} unit="Ω" form={form} /> : "-"}</td>
                        </tr>
                      );
                    })}
                  </tbody>
                </table>
                <div className="muted">
                  十分時間がたった後（定常状態）の実効値フェーザです。角度は電源の初期位相を含めた値です。
                </div>
              </>
            )}
            {parts.length > 0 && !selected && (
              <div className="muted">「選択」（S）で素子をクリックすると、値の変更やくわしい値の表示ができます。</div>
            )}
          </Panel>
        </aside>
      </main>
    </div>
  );
}

const CSS = `
body { margin: 0; background: #14161c; }
#root { width: auto; max-width: none; margin: 0; text-align: left; border: none; display: block; }
.app { color: #e6e9ef; font: 14px/1.5 system-ui, "Segoe UI", "Yu Gothic UI", sans-serif; padding: 12px 16px; }
header { display: flex; flex-wrap: wrap; gap: 10px 24px; align-items: center; }
.title { font-size: 18px; font-weight: 600; }
.modes { display: flex; gap: 6px; align-items: center; }
button.mode { padding: 7px 16px; font-weight: 600; }
button.mode.on { color: #14161c; }
.formula { font-family: ui-monospace, Consolas, monospace; font-size: 12px; white-space: nowrap; }
table.src input { width: 48px; padding: 2px 4px; } table.src .formula { white-space: normal; }
table.src select { padding: 2px 4px; }
table.src td, table.src th { text-align: left; }
.bar { display: flex; flex-wrap: wrap; gap: 10px 20px; margin-top: 10px; }
.tools { display: flex; gap: 6px; flex-wrap: wrap; align-items: center; }
button, select { background: #252a35; color: #e6e9ef; border: 1px solid #39404f; border-radius: 6px;
  padding: 6px 10px; font: inherit; cursor: pointer; }
button:hover { background: #2f3542; }
button.on { background: #ffb02e; color: #14161c; border-color: #ffb02e; font-weight: 600; }
.kbd { margin-left: 6px; font-size: 11px; opacity: 0.6; border: 1px solid currentColor; border-radius: 3px; padding: 0 3px; }
button.play { background: #2e7d4f; border-color: #2e7d4f; }
.time { color: #9aa4b2; min-width: 110px; }
.hint { margin: 10px 0; color: #9aa4b2; min-height: 21px; }
.error { color: #ff6b6b; }
main { display: flex; gap: 16px; align-items: flex-start; flex-wrap: nowrap; } @media (max-width: 760px) { main { flex-wrap: wrap; } }
.board-head { display: flex; align-items: flex-end; justify-content: space-between; }
.board-head .mini-btn { margin: 0 0 4px; }
.badge { display: inline-block; color: #14161c; background: var(--mode); font-weight: 600;
  padding: 2px 12px; border-radius: 6px 6px 0 0; font-size: 13px; }
main > div:first-child { flex: 1; min-width: 300px; position: sticky; top: 8px; } .board { width: 100%; height: auto; display: block; background: #1b1e26; border: 2px solid var(--mode); border-radius: 0 8px 8px 8px; user-select: none; }
aside { width: 420px; display: flex; flex-direction: column; gap: 8px; order: -1; }
section { background: #1b1e26; border: 1px solid #2a2f3b; border-radius: 8px; padding: 8px 12px; }
section.total { border-color: var(--mode); }
.h { font-weight: 600; margin-bottom: 6px; }
.h.fold { cursor: pointer; user-select: none; margin-bottom: 4px; }
.h.fold:hover { color: #ffb02e; }
.tri { display: inline-block; width: 16px; font-size: 10px; color: #7d8594; }
section > .h.fold:last-child { margin-bottom: 0; }
.big { font-size: 15px; margin: 2px 0; font-variant-numeric: tabular-nums; }
.row { display: flex; flex-wrap: wrap; align-items: center; gap: 4px 14px; margin-bottom: 4px; }
.row label { margin: 0; }
.row .muted { margin: 0; }
input.short { width: 64px; }
label.small { font-size: 13px; margin-bottom: 4px; }
label.small select { padding: 3px 8px; }
.mini-btn { margin-left: 10px; padding: 1px 8px; font-size: 12px; }
.name { margin-bottom: 6px; }
label { display: flex; gap: 8px; align-items: center; margin-bottom: 6px; }
input { width: 90px; background: #252a35; color: #e6e9ef; border: 1px solid #39404f; border-radius: 6px; padding: 4px 6px; font: inherit; }
.graph { background: #14161c; border-radius: 6px; display: block; margin-top: 8px; }
.chart { background: #14161c; border-radius: 6px; display: block; margin-top: 8px; }
.phase-note { margin-top: 6px; font-weight: 600; }
.legend { display: flex; gap: 12px; font-size: 12px; margin-top: 4px; }
.muted { color: #7d8594; font-size: 12px; margin-top: 4px; }
table { width: 100%; border-collapse: collapse; font-variant-numeric: tabular-nums; font-size: 13px; }
th, td { text-align: right; padding: 3px 4px; border-bottom: 1px solid #2a2f3b; white-space: nowrap; }
th:first-child, td:first-child { text-align: left; }
table.kv th { text-align: left; font-weight: normal; color: #9aa4b2; }
tr.sel td { color: #ffb02e; }
sup { font-size: 0.75em; }
.help-btn { margin-left: auto; }
.overlay { position: fixed; inset: 0; background: rgba(0,0,0,0.6); display: flex; align-items: flex-start;
  justify-content: center; padding: 30px 16px; overflow-y: auto; z-index: 10; }
.modal { background: #1b1e26; border: 1px solid #39404f; border-radius: 12px; padding: 18px 22px; width: 860px; max-width: 100%; }
.modal-head { display: flex; justify-content: space-between; align-items: center; margin-bottom: 6px; }
.help-item { display: flex; gap: 20px; align-items: flex-start; padding: 16px 0; border-top: 1px solid #2a2f3b; }
.help-item.wide { flex-direction: column; gap: 6px; }
.help-pic { flex: 0 0 300px; display: flex; flex-direction: column; align-items: center; gap: 6px; }
.help-text { flex: 1; }
.help-text h3 { margin: 0 0 6px; font-size: 16px; color: #ffb02e; }
.help-text p, .help-text li { margin: 4px 0; color: #c9ced8; }
.help-text ul { margin: 4px 0; padding-left: 20px; }
.help-pics-row { display: flex; gap: 12px; flex-wrap: wrap; }
.mini { margin-top: 0; }
.arrow-down { color: #9aa4b2; font-size: 13px; }
.keys { flex-direction: row; flex-wrap: wrap; gap: 8px; align-items: flex-start; justify-content: flex-start; }
.keyitem { display: flex; flex-direction: column; align-items: center; gap: 3px; width: 64px; font-size: 11px; color: #9aa4b2; }
.keycap { display: inline-block; min-width: 34px; padding: 6px 0; text-align: center; border: 1px solid #5a6273;
  border-bottom-width: 3px; border-radius: 6px; background: #252a35; color: #e6e9ef; font-weight: 600; font-size: 14px; }
.keycap.wide { min-width: 60px; font-size: 12px; }
.modes-pic { flex-direction: column; }
.mode-card { border: 2px solid; border-radius: 8px; overflow: hidden; }
.mode-name { color: #14161c; font-weight: 600; font-size: 12px; padding: 2px 10px; }
.mini-table { width: auto; font-size: 13px; }
.mini-table td { padding: 2px 8px; }
.react { padding: 3px 0; border-bottom: 1px solid #2a2f3b; }
.react.sel { color: #ffb02e; }
.react .formula { white-space: normal; }
.modal.calc { width: 960px; }
.calc-sec { padding: 10px 0; border-top: 1px solid #2a2f3b; }
.calc-sec h3 { margin: 0 0 6px; font-size: 16px; color: #ffb02e; }
.calc-line { font-family: ui-monospace, Consolas, monospace; font-size: 15px; line-height: 1.9; color: #e6e9ef; }
.calc-line.sub { color: #c792ea; margin-top: 6px; }
.calc-line.ans { color: #81c784; font-weight: 600; }
.calc-line sub { font-size: 0.7em; }
.calc-table { width: auto; font-size: 15px; }
.calc-table td, .calc-table th { padding: 4px 18px 4px 0; text-align: left; }
.calc-btn { margin: 6px 0 0; }
.checks { display: flex; flex-wrap: wrap; gap: 2px 12px; margin-top: 8px; font-size: 13px; }
.checks label { margin: 0; gap: 4px; cursor: pointer; }
.checks input { width: auto; margin: 0; }
`;