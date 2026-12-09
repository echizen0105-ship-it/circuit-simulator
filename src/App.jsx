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
  dc: { label: "直流（DC）", sourceLabel: "直流電源", color: "#4fc3f7" },
  ac: { label: "交流（AC）", sourceLabel: "交流電源", color: "#c792ea" },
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
function Cx({ z, unit, form }) {
  if (!z) return "-";
  const mag = cabs(z);
  if (!isFinite(mag)) return "∞（開放）";
  if (mag < 1e-12) return `0 ${unit}`;
  const [s, p] = prefixOf(Number(mag.toPrecision(3)));
  const u = `${p}${unit}`;
  const m = (mag / s).toPrecision(3);
  const th = carg(z);
  if (form === "polar") {
    return `${m} ∠ ${(th * 180 / Math.PI).toFixed(1)}° ${u}`;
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
  const sources = elements.filter((e) => isSource(e) && nodeOf(e.a) !== nodeOf(e.b));
  const shorted = elements.filter((e) => isSource(e) && nodeOf(e.a) === nodeOf(e.b));
  const m = n + sources.length;
  const results = {};
  if (m === 0 || sources.length === 0) return { results, sources, shorted };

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
  sources.forEach((e, k) => {
    const i = nodeOf(e.a), j = nodeOf(e.b), r = n + k;
    if (i >= 0) { A[i][r] = C(1); A[r][i] = C(1); }
    if (j >= 0) { A[j][r] = C(-1); A[r][j] = C(-1); }
    // 交流：実効値∠初期位相 ／ 直流：そのままの電圧
    const ph = w > 0 ? ((e.phase || 0) * Math.PI) / 180 : 0;
    z[r] = C(e.value * Math.cos(ph), e.value * Math.sin(ph));
  });
  const x = solveComplex(A, z);
  if (!x) return { results, sources, shorted, error: true };

  const volt = (p) => { const k = nodeOf(p); return k < 0 ? C(0) : x[k]; };
  for (const e of elements) {
    const v = csub(volt(e.a), volt(e.b));
    let i = null;
    const y = admittance(e, w);
    if (y) i = cmul(y, v);
    if (isSource(e)) {
      const k = sources.indexOf(e);
      i = k >= 0 ? C(-x[n + k].re, -x[n + k].im) : null; // ＋端子から出ていく電流
    }
    results[e.id] = { v, i, z: w > 0 && !isShort(e) ? impedance(e, w) : null };
  }
  // 交流では、素子を置いた向きによって角度が 180° ずれて見えないよう、
  // 各素子の電流の向きを「電源から流れ出る電流」とそろえて表示する（電圧も同じ向きで測る）
  if (w > 0 && sources.length > 0) {
    const iRef = results[sources[0].id].i;
    for (const e of elements) {
      const r = results[e.id];
      if (isSource(e) || !r.i || cabs(iRef) < 1e-15) continue;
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
  const sources = elements.filter((e) => isSource(e) && nodeOf(e.a) !== nodeOf(e.b));
  const m = n + sources.length;
  const results = {};
  const shorted = elements.some((e) => isSource(e) && nodeOf(e.a) === nodeOf(e.b));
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
  for (let k = 0; k < n; k++) A[k][k] += 1e-9; // どこにもつながらない点対策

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
  sources.forEach((e, k) => {
    const i = nodeOf(e.a), j = nodeOf(e.b), r = n + k;
    if (i >= 0) { A[i][r] += 1; A[r][i] += 1; }
    if (j >= 0) { A[j][r] -= 1; A[r][j] -= 1; }
    // 交流は 実効値 × √2 が最大値
    const ph = ((e.phase || 0) * Math.PI) / 180;
    z[r] = mode === "dc" ? e.value : Math.SQRT2 * e.value * Math.sin(2 * Math.PI * freq * t + ph);
  });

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
    if (isSource(e)) {
      const k = sources.indexOf(e);
      i = k >= 0 ? -x[n + k] : null;
    }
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
  let v = fmt(Math.abs(r.v), "V");
  if (Math.abs(r.v) > 1e-6) v += `（${r.v > 0 ? sideName(e.a, e.b) : sideName(e.b, e.a)}が＋）`;
  const f = flowAB(e, r);
  let i = "-";
  if (f !== null) {
    i = fmt(Math.abs(f), "A");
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
  const unit = isSource(e) && mode === "ac" ? "V" : TYPES[e.type].unit;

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
              <Symbol type={e.type} mode={mode} />
            </g>
          </>
        )}
        {/* クリックしやすくするための透明な太線 */}
        <line x1={0} y1={0} x2={len} y2={0} stroke="transparent" strokeWidth={18} />
      </g>
      {isSource(e) && (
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

// フェーザ図：原点から V̇ と İ の矢印、実軸からの角度を弧で表示
function PhasorDiagram({ v, i }) {
  const W = 380, H = 270, cx = W / 2, cy = H / 2, L = 105;
  const arrow = (z, color, label, arcR) => {
    if (!z || cabs(z) < 1e-15) return null;
    const th = carg(z);
    const x = cx + L * Math.cos(th), y = cy - L * Math.sin(th);
    const hx = 10 * Math.cos(th), hy = -10 * Math.sin(th);
    const px = 5 * Math.sin(th), py = 5 * Math.cos(th);
    const d = deg(z);
    const ax = cx + arcR * Math.cos(th), ay = cy - arcR * Math.sin(th);
    const mid = th / 2;
    return (
      <g>
        {Math.abs(d) > 0.5 && (
          <>
            <path d={`M ${cx + arcR} ${cy} A ${arcR} ${arcR} 0 0 ${th > 0 ? 0 : 1} ${ax} ${ay}`}
              fill="none" stroke={color} strokeWidth={1.2} strokeDasharray="3 3" />
            <text x={cx + (arcR + 26) * Math.cos(mid)} y={cy - (arcR + 26) * Math.sin(mid) + 4}
              fill={color} fontSize={12} textAnchor="middle">{d < 0 ? "−" : ""}{Math.abs(d).toFixed(1)}°</text>
          </>
        )}
        <line x1={cx} y1={cy} x2={x} y2={y} stroke={color} strokeWidth={3} />
        <polygon points={`${x},${y} ${x - hx + px},${y - hy + py} ${x - hx - px},${y - hy - py}`} fill={color} />
        <text x={cx + (L + 16) * Math.cos(th)} y={cy - (L + 16) * Math.sin(th) + 5}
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
      {arrow(v, COL_V, "V", 34)}
      {arrow(i, COL_I, "I", 52)}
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

// ===== アプリ本体 =====
export default function App() {
  const [mode, setMode] = useState("dc");
  const [freq, setFreq] = useState(50);
  const [freqText, setFreqText] = useState("50");
  const [form, setForm] = useState("polar");
  const [elements, setElements] = useState([]);
  const [tool, setTool] = useState("wire"); // 最初は導線
  const [pending, setPending] = useState(null); // 1点目にクリックした点
  const [hover, setHover] = useState(null);
  const [selectedId, setSelectedId] = useState(null);
  const [running, setRunning] = useState(false);
  const [speed, setSpeed] = useState(1);
  const [results, setResults] = useState({});
  const [error, setError] = useState(null);
  const [time, setTime] = useState(0);
  const [history, setHistory] = useState([]);
  const [flows, setFlows] = useState({ list: [], els: null }); // 電流の流れ（動く点）と、計算に使った回路
  const [peak, setPeak] = useState(0);

  const sim = useRef({ t: 0, vPrev: {}, iPrev: {} });
  const phase = useRef({}); // 動く点の位置
  const peakRef = useRef(0); // これまでで一番大きい電流（点の速さの基準）
  const nextId = useRef(1);
  const counters = useRef({});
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
    const t = TYPES[tool];
    counters.current[t.short] = (counters.current[t.short] || 0) + 1;
    const e = {
      id: nextId.current++,
      type: tool,
      a: pending,
      b: p,
      value: t.def,
      phase: 0,
      name: tool === "wire" ? "導線" : `${t.short}${counters.current[t.short]}`,
    };
    // 素子を導線の上に置いたら、重なった導線を取り除いて組み込む
    const base = tool === "wire" ? elements : cutWires(elements, pending, p, () => nextId.current++);
    setElements([...base, e]);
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
        KeyE: "source", KeyS: "select", KeyD: "delete",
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
    { id: "delete", label: "削除", key: "D" },
  ];

  const selected = elements.find((e) => e.id === selectedId);
  // 最後に計算したときから回路が変わっていたら、古い計算結果（動く点・矢印・表）は出さない
  const fresh = flows.els === elements;
  const placing = tool !== "select" && tool !== "delete";
  const parts = elements.filter((e) => e.type !== "wire");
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
  const mc = MODES[mode].color;

  // 合成抵抗・合成インピーダンス・合成アドミタンス（電源が1つのとき）
  let total = null;
  let totalMsg = null;
  if (steady.shorted.length > 0 && steady.sources.length + steady.shorted.length === 1) {
    total = { Z: C(0), Y: C(Infinity), short: true };
  } else if (steady.sources.length + steady.shorted.length === 0) totalMsg = "電源を置くと表示されます";
  else if (steady.shorted.length > 0) totalMsg = "電源がショートしているため、合成値は表示できません";
  else if (steady.sources.length > 1) totalMsg = "電源が2つ以上あるため、合成値は表示できません";
  else if (steady.error) totalMsg = "計算できません";
  else {
    const r = steady.results[steady.sources[0].id];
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
        <div className="title">電気回路シミュレーター</div>
        <div className="modes">
          {Object.entries(MODES).map(([id, m]) => (
            <button key={id} className={mode === id ? "mode on" : "mode"}
              style={mode === id ? { background: m.color, borderColor: m.color } : null}
              onClick={() => changeMode(id)}>
              {m.label}
            </button>
          ))}
        </div>
      </header>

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
          <button onClick={() => { setElements([]); setSelectedId(null); reset(); }}>全消去</button>
        </div>
      </div>

      <div className="hint">
        {placing
          ? pending
            ? "2点目をクリックかEnter（縦か横にまっすぐ置かれます。同じ点でもう一度押すとキャンセル）"
            : `点をクリックかEnterで「${toolLabel(tool)}」の始まりを決めてください${tool === "source" ? "（1点目が＋側）" : ""}　※矢印キーでも点を動かせます`
          : tool === "select"
            ? "素子をクリックすると値の変更やグラフ表示ができます"
            : "消したい素子をクリックしてください"}
        {error && <span className="error">　⚠ {error}</span>}
      </div>

      <main>
        <div>
          <div className="badge">{mode === "dc" ? "直流回路" : `交流回路　${freq} Hz`}</div>
          <svg viewBox={`0 0 ${(COLS - 1) * GRID + 40} ${(ROWS - 1) * GRID + 40}`} className="board"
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
            <section className="total">
              <div className="h">交流の条件</div>
              <label>
                周波数 f
                <input type="number" min="0.1" step="any" value={freqText}
                  onChange={(ev) => {
                    setFreqText(ev.target.value);
                    const v = Number(ev.target.value);
                    if (v > 0) setFreq(v);
                  }} />
                Hz
              </label>
              <div className="big">
                角周波数 ω = 2πf = 2π × {freq} = {(2 * Math.PI * freq).toPrecision(4)} rad/s
              </div>
              <div className="muted">周期 T = 1/f = {fmt(1 / freq, "s")}</div>
              {elements.filter(isSource).length > 0 && (
                <table className="src">
                  <thead>
                    <tr><th>電源</th><th>実効値 E</th><th>初期位相 θ</th><th>瞬時値の式</th></tr>
                  </thead>
                  <tbody>
                    {elements.filter(isSource).map((e) => (
                      <tr key={e.id}>
                        <td>{e.name}</td>
                        <td>
                          <input type="number" min="0" step="any" value={e.value}
                            onChange={(ev) => update(e.id, { value: Number(ev.target.value) })} /> V
                        </td>
                        <td>
                          <input type="number" step="any" value={e.phase || 0}
                            onChange={(ev) => update(e.id, { phase: Number(ev.target.value) })} /> °
                        </td>
                        <td className="formula">
                          e = {(Math.SQRT2 * e.value).toPrecision(3)} sin({(2 * Math.PI * freq).toPrecision(4)}t
                          {(e.phase || 0) < 0 ? " − " : " + "}{Math.abs(e.phase || 0)}°) V
                        </td>
                      </tr>
                    ))}
                  </tbody>
                </table>
              )}
            </section>
          )}

          {/* 回路全体 */}
          <section className="total">
            <div className="h">回路全体（電源から見た値）</div>
            {mode === "ac" && (
              <label>
                表示形式
                <select value={form} onChange={(e) => setForm(e.target.value)}>
                  {FORMS.map((f) => <option key={f.id} value={f.id}>{f.label}</option>)}
                </select>
              </label>
            )}
            {total ? (
              mode === "dc" ? (
                <div className="big">
                  合成抵抗 R = {total.short ? "0 Ω（短絡）" : total.open ? "∞（開放：電流が流れ続けない）" : fmt(total.Z.re, "Ω")}
                </div>
              ) : (
                <>
                  <div className="big">合成インピーダンス Ż = {total.short ? "0 Ω（短絡）" : <Cx z={total.Z} unit="Ω" form={form} />}</div>
                  <div className="big">合成アドミタンス Ẏ = {total.short ? "∞（短絡）" : <Cx z={total.Y} unit="S" form={form} />}</div>
                </>
              )
            ) : (
              <div className="muted">{totalMsg}</div>
            )}
            {total && total.short && (
              <div className="error">⚠ 電源の＋と−が抵抗なしでつながっています。実際の回路では電流が非常に大きくなり危険です。</div>
            )}
          </section>

          {/* フェーザ図と波形（交流のみ） */}
          {mode === "ac" && (() => {
            const target = (selected && selected.type !== "wire" ? selected : null) || elements.find(isSource);
            const r = target && steady.results[target.id];
            if (!r) return (
              <section>
                <div className="h">フェーザ図と波形</div>
                <div className="muted">交流電源を置くと表示されます</div>
              </section>
            );
            const d = r.i && cabs(r.i) > 1e-15 && cabs(r.v) > 1e-15 ? phaseDiff(r.i, r.v) : null;
            return (
              <section>
                <div className="h">フェーザ図と波形：{target.name}（{isSource(target) ? "交流電源" : TYPES[target.type].label}）</div>
                <div className="formula" style={{ color: COL_V }}>V̇ = <Cx z={r.v} unit="V" form="polar" />　v = {wave(r.v, "V")}</div>
                <div className="formula" style={{ color: COL_I }}>İ = <Cx z={r.i} unit="A" form="polar" />　i = {wave(r.i, "A")}</div>
                {d !== null && (
                  <div className="phase-note">
                    {Math.abs(d) < 0.5
                      ? "電流 i と電圧 v は同相（位相差 0°）"
                      : `電流 i の位相は、電圧 v の位相より ${Math.abs(d).toFixed(1)}° だけ${d > 0 ? "進んでいる" : "遅れている"}`}
                  </div>
                )}
                <PhasorDiagram v={r.v} i={r.i} />
                <WaveChart v={r.v} i={r.i} />
                <div className="muted">
                  {selected ? "" : "素子を「選択」でクリックすると、その素子の図に切り替わります。"}
                  矢印と波の大きさは、電圧と電流でそれぞれ見やすい大きさにそろえています（長さの比較は同じ種類どうしで）。
                </div>
              </section>
            );
          })()}

          {/* 選択中の素子 */}
          <section>
            <div className="h">選択中の素子</div>
            {selected && selected.type !== "wire" ? (
              <>
                <div className="name">
                  {selected.name}（{isSource(selected) ? MODES[mode].sourceLabel : TYPES[selected.type].label}）
                </div>
                <label>
                  {isSource(selected) ? "電圧" : "値"}
                  <input type="number" min="0" step="any" value={selected.value}
                    onChange={(ev) => update(selected.id, { value: Number(ev.target.value) })} />
                  {isSource(selected) && mode === "ac" ? "V（実効値）" : TYPES[selected.type].unit}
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
                        {steady.results[selected.id].z && (
                          <>
                            <tr><th>インピーダンス Ż</th><td><Cx z={steady.results[selected.id].z} unit="Ω" form={form} /></td></tr>
                            <tr><th>アドミタンス Ẏ</th><td><Cx z={cdiv(C(1), steady.results[selected.id].z)} unit="S" form={form} /></td></tr>
                          </>
                        )}
                      </tbody>
                    </table>
                  </>
                )}
                <Graph data={history} />
              </>
            ) : (
              <div className="muted">「選択」ツールで素子をクリックしてください</div>
            )}
          </section>

          {/* 各素子の一覧 */}
          <section>
            <div className="h">各素子の値</div>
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
          </section>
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
table.src input { width: 60px; padding: 2px 4px; }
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
main { display: flex; gap: 16px; align-items: flex-start; flex-wrap: wrap; }
.badge { display: inline-block; color: #14161c; background: var(--mode); font-weight: 600;
  padding: 2px 12px; border-radius: 6px 6px 0 0; font-size: 13px; }
main > div:first-child { flex: 1; min-width: 500px; } .board { width: 100%; height: auto; display: block; background: #1b1e26; border: 2px solid var(--mode); border-radius: 0 8px 8px 8px; user-select: none; }
aside { width: 420px; display: flex; flex-direction: column; gap: 12px; }
section { background: #1b1e26; border: 1px solid #2a2f3b; border-radius: 8px; padding: 12px; }
section.total { border-color: var(--mode); }
.h { font-weight: 600; margin-bottom: 8px; }
.big { font-size: 16px; margin: 4px 0; font-variant-numeric: tabular-nums; }
.name { margin-bottom: 6px; }
label { display: flex; gap: 8px; align-items: center; margin-bottom: 8px; }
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
`;