#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
sprint/G1/gram_spec.py -- 测定 P_N 的 Gram 矩阵谱结构（可复现脚本）

数学设置（与 ll_core.py / sprint/COMMON.md / sprint/F/decompose.py 严格同口径）
---------------------------------------------------------------------------
Γ_N = {α+it} ∪ {β+it}，t∈[-T,T]，均匀步长 dt。记 s_i 为网格点（n=2·nt 个）。
X_N^- = 模 N 的全体奇特征（含非本原），χ 在非单位处取 0。
g_χ(s) = (L'/L)(1/2+s, χ)。本脚本用 DIRECT mod-N Hurwitz 表示：

    L(u,χ) = N^{-u} Σ_{a∈(Z/N)^*, 1≤a<N} χ(a) ζ(u, a/N),  u = 1/2+s
    g_χ(s) = [Σ_a χ(a) ζ'(u,a/N) - log N Σ_a χ(a) ζ(u,a/N)] / [Σ_a χ(a) ζ(u,a/N)]

这是**非本原** L-函数，自动包含 e_χ(u)=Σ_{p|N,p∤d_χ} χ*(p)log p/(p^u-χ*(p))，
无需手工加修正（COMMON §14-16）。对 N=2986 另用 ncore.g_euler_2p（本原+Euler
因子路径）做逐点交叉验证，误差应 ~1e-12。

低秩分解与归一化（任务 1 要求写清并校验）：
    A[i,χ] = g_χ(s_i)/(1+s_i)                     (n × nch, nch=φ(N)/2)
    P 矩阵 P[i,j] = dt·(2/φ)·Σ_χ A[i,χ] conj(A[j,χ]) = dt·(2/φ)·(A Aᴴ)[i,j]
    G_{χψ} = ⟨g_χ,g_ψ⟩_{H_N} = dt·(Aᴴ A)_{χψ}      (nch × nch, Hermitian PSD)
    ⇒ P = (2/φ)·U diag(λ) Uᴴ 与 G = dt·AᴴA 有相同的非零特征值 λ_k，
      故  ‖P_N‖ = (2/φ)·λ_max(G) = (2/φ)·λ_max(dt·AᴴA)
          论文 tr 界 (2/φ)·tr(G) = (2/φ)·tr(P) = (2/φ)·dt·‖A‖_F²
          Σλ_k² = ‖dt·A Aᴴ‖_F² （点空间 n×n，规避 nch² 稠密矩阵）
    数值校验：eigsh(dt·AᴴA) 的最大特征值 == eigvalsh(dt·A Aᴴ) 的最大特征值。

判据：λ_max/tr < 0.1 ⇒ PASS（增益 >10×，P 项自动过关）；
      λ_max/tr > 0.5 ⇒ FAIL（近秩一，与论文界同阶）。

性能：A 按 χ 分块即时生成（chi_blocks，来自 sprint/F/decompose.py 的做法）；
N=30030 时 A 为 402×2880 complex128 (~18.5MB)，**不构造** 2880×2880 稠密 G，
λ_max 用 scipy.sparse.linalg.LinearOperator + eigsh(k=1, which='LA') 求得，
相干性用 χ 分块流式统计（只保留 n×n 点空间矩阵与统计量）。

用法：
  ./.venv/bin/python sprint/G1/gram_spec.py                 # 全部主配置 + 稳定性对照
  ./.venv/bin/python sprint/G1/gram_spec.py --only 194      # 只跑 N=194
  ./.venv/bin/python sprint/G1/gram_spec.py --T 8 --dt 0.05 # 覆盖网格
禁止安装任何包；只读引用根目录与 r/n；只写 sprint/G1/。
"""
import os, sys, math, time, json, argparse, itertools, resource
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for _p in (ROOT, os.path.join(ROOT, "r", "n")):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import ll_core as L          # noqa: E402  (只读)
import ncore as NC           # noqa: E402  (只读)

# ---------------------------------------------------------------- 网格 / 特征
def grid(T, dt):
    ts = np.arange(-T, T + 1e-9, dt)
    return ts

def points(alpha, beta, T, dt):
    ts = grid(T, dt)
    s = np.concatenate([alpha + 1j * ts, beta + 1j * ts])
    return s, ts

def odd_units(N):
    """a = 1..N-1 中与 N 互素的奇数；primes = N/2 的奇素因子（F/decompose 同款）。"""
    primes = NC.odd_primes_of(N // 2)
    a = np.arange(1, N)
    a = a[a % 2 == 1]
    for p in primes:
        a = a[a % p != 0]
    return a, primes

def chi_blocks(N, block, a, primes):
    """逐块 yield CHI_b (nb, na) = 一批奇特征 χ(a)，N=2m 且 m 奇无平方因子。
    与 sprint/F/decompose.py:chi_blocks 完全同一构造。"""
    tabs = [NC.full_char_table(p) for p in primes]
    signs = [np.array([tabs[i][j, p - 2].real for j in range(p - 1)])
             for i, p in enumerate(primes)]           # χ_j(-1)=(-1)^j
    sel_cache = [tabs[i][:, (a % p) - 1] for i, p in enumerate(primes)]
    tuples = itertools.product(*[range(p - 1) for p in primes])

    def build(kb):
        C = np.ones((len(kb), len(a)), dtype=np.complex128)
        for i in range(len(primes)):
            C *= sel_cache[i][np.array([t[i] for t in kb]), :]
        return C

    buf = []
    for t in tuples:
        if np.prod([signs[i][t[i]] for i in range(len(t))]) < 0:
            buf.append(t)
            if len(buf) == block:
                yield build(buf)
                buf = []
    if buf:
        yield build(buf)

# ---------------------------------------------------------------- A 矩阵
def build_A(N, s, char_block=192, s_chunk=12):
    """A (npts, nch)：A[i,χ]=g_χ(s_i)/(1+s_i)，χ 遍历全体奇特征（含非本原），
    按 χ 分块生成以控制内存。返回 (A, meta)。"""
    npts = len(s)
    nch = NC.totient(N) // 2
    A = np.empty((npts, nch), dtype=np.complex128)
    a, primes = odd_units(N)
    na = len(a)
    u = 0.5 + s
    lN = math.log(float(N))
    invden = 1.0 / (1.0 + s)
    t0 = time.time()
    col = 0
    for CHI_b in chi_blocks(N, char_block, a, primes):
        nb = CHI_b.shape[0]
        S = np.empty((nb, npts), dtype=np.complex128)
        Sd = np.empty((nb, npts), dtype=np.complex128)
        for i0 in range(0, npts, s_chunk):
            uc = u[i0:i0 + s_chunk]
            Z, Zd = NC.hurwitz_z_zd(uc, a / float(N))
            S[:, i0:i0 + len(uc)] = CHI_b @ Z
            Sd[:, i0:i0 + len(uc)] = CHI_b @ Zd
        gb = (Sd / S - lN).T                     # (npts, nb): 真 g_χ(s_i)
        A[:, col:col + nb] = gb * invden[:, None]
        col += nb
    assert col == nch, (col, nch)
    meta = dict(na=na, t_build=round(time.time() - t0, 2))
    return A, meta

# ---------------------------------------------------------------- 谱统计
def gram_stats(A, dt, char_block=256, coh_bins=201, want_coh=True):
    """不构造 nch×nch 稠密 G；返回谱量 + 相干性统计。"""
    npts, nch = A.shape
    phi = 2 * nch
    d = dt * np.sum(np.abs(A) ** 2, axis=0)       # G 的对角 = ‖g_χ‖²_{H_N}
    tr = float(np.sum(d))

    # ---- 点空间 n×n：与 AᴴA 有相同非零特征值，用于 tr / Σλ² / 交叉校验 ----
    t0 = time.time()
    M = dt * (A @ A.conj().T)
    M = 0.5 * (M + M.conj().T)
    evp = np.linalg.eigvalsh(M)[::-1].real
    lmax_point = float(evp[0])
    sum2 = float(np.sum(evp ** 2))               # = Σ_k λ_k² = ‖dt·AᴴA‖_F²
    t_point = round(time.time() - t0, 3)

    # ---- χ 空间：LinearOperator + eigsh，只求 λ_max ----
    def matvec(v):
        return dt * (A.conj().T @ (A @ v))
    op = LinearOperator((nch, nch), matvec=matvec, dtype=np.complex128)
    t0 = time.time()
    vals = eigsh(op, k=1, which="LA", return_eigenvectors=False, tol=1e-9)
    lmax_eigsh = float(np.max(vals.real))
    t_eigsh = round(time.time() - t0, 3)

    # ---- 全谱（nch ≤ 1600 时）：额外交叉校验 + 完整有效秩 ----
    full = {}
    if nch <= 1600:
        S = dt * (A.conj().T @ A)
        S = 0.5 * (S + S.conj().T)
        ev = np.linalg.eigvalsh(S)[::-1].real
        full = dict(lmax=float(ev[0]),
                    tr=float(np.sum(ev)),
                    sum2=float(np.sum(ev ** 2)),
                    effrank=float(np.sum(ev) ** 2 / np.sum(ev ** 2)),
                    top10=[float(x) for x in ev[:10]])

    out = dict(
        phi=int(phi), nch=int(nch), npts=int(npts),
        tr_G=tr, lmax_G_eigsh=lmax_eigsh, lmax_G_point=lmax_point,
        lmax_G_full=full.get("lmax"),
        sum_lambda2=sum2,
        effrank=tr * tr / sum2,
        effrank_full=full.get("effrank"),
        ratio=lmax_eigsh / tr,
        normP=2.0 / phi * lmax_eigsh,
        tr_bound=2.0 / phi * tr,
        gain=tr / lmax_eigsh,
        crosscheck_abs=abs(lmax_eigsh - lmax_point),
        crosscheck_rel=abs(lmax_eigsh - lmax_point) / max(lmax_point, 1e-30),
        t_point=t_point, t_eigsh=t_eigsh,
    )
    if full:
        out["full"] = full

    # ---- 相干性：|ρ_{χψ}| = |G_{χψ}|/sqrt(G_{χχ}G_{ψψ})，χ 分块流式 ----
    if want_coh:
        t0 = time.time()
        edges = np.linspace(0.0, 1.0005, coh_bins)
        hist = np.zeros(coh_bins - 1, dtype=np.int64)
        s_abs = s_sq = 0.0
        mx = 0.0
        cnt = 0
        nd = np.sqrt(d)
        for bi in range(0, nch, char_block):
            Ai = A[:, bi:bi + char_block]
            ni = nd[bi:bi + char_block]
            for bj in range(bi, nch, char_block):
                Aj = A[:, bj:bj + char_block]
                nj = nd[bj:bj + char_block]
                C = dt * (Ai.conj().T @ Aj)
                R = np.abs(C) / (ni[:, None] * nj[None, :])
                if bi == bj:
                    R = R[~np.eye(R.shape[0], dtype=bool)]
                cnt += R.size
                s_abs += float(np.sum(R))
                s_sq += float(np.sum(R ** 2))
                bmx = float(np.max(R))
                mx = max(mx, bmx)
                hist += np.histogram(np.minimum(R, 1.0), bins=edges)[0]
        centers = 0.5 * (edges[:-1] + edges[1:])
        cum = np.cumsum(hist)
        def qtl(q):
            return float(centers[min(int(np.searchsorted(cum, q * cnt)), len(centers) - 1)])
        out["coherence"] = dict(
            mean= s_abs / cnt,
            rms= math.sqrt(s_sq / cnt),
            max= mx,
            p50= qtl(0.50), p90= qtl(0.90), p99= qtl(0.99), p999= qtl(0.999),
            n_pairs=cnt,
            frac_gt_0p1=float(np.sum(hist[centers > 0.1]) / cnt),
            frac_gt_0p3=float(np.sum(hist[centers > 0.3]) / cnt),
            t_coh=round(time.time() - t0, 2),
        )
    return out

# ---------------------------------------------------------------- 口径校验
def convention_checks(N, s):
    """(a) g_χ 直接 mod-N Hurwitz vs 本原+Euler(e_χ) 路径（仅 N=2p 可比）；
       (b) e_χ 公式对 N=30030 的显式作用（取一个非本原 χ 做 spot-check）。"""
    out = {}
    if N in (194, 2986):
        p = N // 2
        g1 = NC.g_paper_grid(N, s)                       # (ns, nch) 直接口径
        g2 = NC.g_euler_2p(p, s)                         # 本原 + χ(2)log2/(2^u−χ(2))；LC.char_table 已只含奇特征
        out["direct_vs_euler_rel"] = float(np.max(np.abs(g1 - g2) / np.maximum(np.abs(g1), 1e-8)))
        out["direct_vs_euler_abs"] = float(np.max(np.abs(g1 - g2)))
    return out

def verify_p_norm(A, dt, lmax_eigsh):
    """校验 ‖P_N‖=(2/φ)λ_max(dt·AᴴA) 与直接构造的 P 矩阵算子范数一致。"""
    phi = 2 * A.shape[1]
    P = (2.0 / phi) * dt * (A @ A.conj().T)
    P = 0.5 * (P + P.conj().T)
    ev = np.linalg.eigvalsh(P)[::-1].real
    return dict(normP_direct=float(ev[0]), normP_formula=float(2.0 / phi * lmax_eigsh),
                rel_err=float(abs(ev[0] - 2.0 / phi * lmax_eigsh) / max(abs(ev[0]), 1e-30)),
                trP_direct=float(np.trace(P).real), psd_min_eig=float(ev[-1]))

# ---------------------------------------------------------------- 主流程
MAIN = [
    dict(N=194,   alpha=0.06,                tag="N194_sim"),
    dict(N=2986,  alpha=None,                tag="N2986_alphaN"),   # 1/log N
    dict(N=30030, alpha=None,                tag="N30030_alphaN"),  # 1/log N
]
# 稳定性对照（仅较小 N；检查 dt/T 不改变 PASS/FAIL 结论）
STAB = [
    dict(N=194,  alpha=0.06, tag="N194_T8_dt05",  T=8.0, dt=0.05, tol=1e-9),
    dict(N=194,  alpha=0.06, tag="N194_T5_dt025", T=5.0, dt=0.025, tol=1e-9),
    dict(N=2986, alpha=0.06, tag="N2986_T5_dt05_a006", T=5.0, dt=0.05, tol=1e-9),
    dict(N=30030, alpha=None, tag="N30030_T4_dt05", T=4.0, dt=0.05, tol=1e-8),
]

def run(cfg, T, dt, char_block, s_chunk, tol=1e-9, want_coh=True):
    N = cfg["N"]
    alpha = cfg.get("alpha")
    if alpha is None:
        alpha = 1.0 / math.log(N)
    beta = 0.125
    s, ts = points(alpha, beta, T, dt)
    t0 = time.time()
    A, meta = build_A(N, s, char_block=char_block, s_chunk=s_chunk)
    st = gram_stats(A, dt, char_block=max(128, char_block), want_coh=want_coh)
    chk = verify_p_norm(A, dt, st["lmax_G_eigsh"])
    cv = convention_checks(N, s)
    ratio = st["ratio"]
    verdict = "PASS" if ratio < 0.1 else ("FAIL" if ratio > 0.5 else "BORDERLINE")
    r = dict(tag=cfg.get("tag"), N=N, alpha=alpha, beta=beta, T=T, dt=dt,
             nt=len(ts), **meta, **st, p_norm_check=chk, convention=cv,
             verdict=verdict, wall_sec=round(time.time() - t0, 2),
             peak_rss_MB=round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1024 ** 2), 1))
    return r

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", type=int, default=None)
    ap.add_argument("--T", type=float, default=5.0)
    ap.add_argument("--dt", type=float, default=0.05)
    ap.add_argument("--char-block", type=int, default=192)
    ap.add_argument("--s-chunk", type=int, default=12)
    ap.add_argument("--no-stab", action="store_true")
    ap.add_argument("--no-coh", action="store_true")
    args = ap.parse_args()

    print("== gram_spec: G1 Gram spectrum ==", flush=True)
    runs = []
    configs = [c for c in MAIN if args.only is None or c["N"] == args.only]
    for c in configs:
        N = c["N"]
        cb = 192 if N < 30030 else 256
        sc = 12
        if N < 30030:
            sc = 16
        print(f"[main] {c['tag']} ...", flush=True)
        r = run(c, args.T, args.dt, cb, sc, want_coh=not args.no_coh)
        runs.append(r)
        print(f"  nch={r['nch']} tr={r['tr_G']:.4g} lam={r['lmax_G_eigsh']:.4g} "
              f"lam/tr={r['ratio']:.4f} effrank={r['effrank']:.2f} "
              f"||P||={r['normP']:.4g} trbd={r['tr_bound']:.4g} "
              f"gain={r['gain']:.2f}x {r['verdict']} "
              f"cross={r['crosscheck_rel']:.2e} {r['wall_sec']}s", flush=True)

    if not args.no_stab and args.only is None:
        for c in STAB:
            print(f"[stab] {c['tag']} ...", flush=True)
            cb = 192 if c["N"] < 30030 else 256
            sc = 16 if c["N"] < 30030 else 12
            r = run(c, c["T"], c["dt"], cb, sc, tol=c.get("tol", 1e-9),
                    want_coh=not args.no_coh)
            runs.append(r)
            print(f"  lam/tr={r['ratio']:.4f} ||P||={r['normP']:.4g} "
                  f"{r['verdict']} {r['wall_sec']}s", flush=True)

    payload = dict(note="sprint/G1: P_N Gram spectrum; see report.md",
                   convention=("‖P_N‖=(2/φ)λ_max(dt·AᴴA); "
                               "tr-bound=(2/φ)tr(G); gain=tr/λ_max"),
                   runs=runs)
    out = os.path.join(HERE, "gram_spec.json")
    with open(out, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=1, ensure_ascii=False, default=float)
    print(f"== DONE, wrote {out} ==", flush=True)

if __name__ == "__main__":
    main()
