#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""h/b/build_spec.py -- P_N 的 chi 空间 Gram 矩阵谱 + 前十特征向量（可复现）

口径（与 sprint/COMMON.md、sprint/G1/gram_spec.py 严格一致）:
  Gamma_N = {alpha+it} U {beta+it}, t in [-T,T], 步长 dt;  alpha=1/log N, beta=1/8.
  g_chi(s) = (L'/L)(1/2+s, chi) 的 **直接 mod-N Hurwitz 表示**（含非本原 Euler 因子
  e_chi，即论文口径；N=2p 时 e_chi 只有 p=2 项 chi(2)log2/(2^u-chi(2))）。
  A[i,chi] = g_chi(s_i)/(1+s_i)
  G = dt * A^H A   (chi 空间 Gram, nch x nch)
  用 A 的 SVD: A = U S V^H => G = dt * V S^2 V^H, 特征值 mu_k = dt*sigma_k^2,
  特征向量 v_k = V[:,k] = conj(Vh[k,:]).

校验:
  (a) A 的 g 与 ncore.g_euler_2p(N//2, s) 的逐点相对误差（论文口径含 e_chi）
  (b) A^H A 的最大特征值与 (A A^H) 的最大特征值一致

输出（h/b/data/）:
  spec_N{N}_T{T}_dt{dt}.npz : eigs(top 50), V10(10 x nch), U10 时域 u_k(s),
                              tr, sum2, effrank, 网格参数; 主 N 另存 A(压缩)
  spec_summary.json
用法: ./.venv/bin/python h/b/build_spec.py [--only N] [--skip-N30030]
"""
import os, sys, math, time, json, argparse, itertools
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for _p in (ROOT, os.path.join(ROOT, "r", "n")):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import ll_core as LC     # noqa: E402  (只读)
import ncore as NC       # noqa: E402  (只读)

DATA = os.path.join(HERE, "data")
os.makedirs(DATA, exist_ok=True)


# ------------------------------------------------------------------ 网格 / 特征
def grid(T, dt):
    return np.arange(-T, T + 1e-9, dt)

def points(alpha, beta, T, dt):
    ts = grid(T, dt)
    return np.concatenate([alpha + 1j * ts, beta + 1j * ts]), ts

def odd_units(N):
    """a = 1..N-1 中与 N 互素的奇数（N=2*m, m 奇）；primes = N/2 的奇素因子。"""
    primes = NC.odd_primes_of(N // 2)
    a = np.arange(1, N)
    a = a[a % 2 == 1]
    for p in primes:
        a = a[a % p != 0]
    return a, primes

def chi_blocks(N, block, a, primes):
    """逐块 yield CHI_b (nb, na)：一批奇特征 chi(a)（与 G1/F 完全同构造）。"""
    tabs = [NC.full_char_table(p) for p in primes]
    signs = [np.array([tabs[i][j, p - 2].real for j in range(p - 1)])
             for i, p in enumerate(primes)]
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


def build_A(N, s, char_block=192, s_chunk=16):
    """A (npts, nch)：A[i,chi]=g_chi(s_i)/(1+s_i)，chi 遍历全体奇特征（含非本原）。"""
    npts = len(s)
    nch = NC.totient(N) // 2
    A = np.empty((npts, nch), dtype=np.complex128)
    a, primes = odd_units(N)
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
        gb = (Sd / S - lN).T
        A[:, col:col + nb] = gb * invden[:, None]
        col += nb
    assert col == nch, (col, nch)
    return A, dict(na=len(a), nch=nch, npts=npts, t_build=round(time.time() - t0, 2))


def char_labels_2p(N):
    """N=2p, p 奇素数：返回 chi 顺序对应的 j 与 chi(2)（与 chi_blocks 同序）。"""
    p = N // 2
    tab = NC.full_char_table(p)      # tab[j, a-1] = chi_j(a)
    tabO = tab[1::2, :]              # j = 1,3,...,p-2
    j = np.arange(1, p, 2)
    chi2 = tabO[:, 1]                # a=2
    return dict(j=j, chi2=chi2, p=p)


def convention_check(N, s):
    """g 直接 mod-N 表示 vs 本原+Euler(e_chi) 路线（仅 N=2p 可比）。"""
    if N // 2 * 2 != N:
        return {}
    p = N // 2
    # 只取一小批点做校验
    idx = np.linspace(0, len(s) - 1, min(6, len(s))).astype(int)
    A, _ = build_A(N, s[idx])
    g1 = A * (1.0 + s[idx])[:, None]
    g2 = NC.g_euler_2p(p, s[idx])
    return dict(n_chk=int(len(idx)),
                max_rel=float(np.max(np.abs(g1 - g2) / np.maximum(np.abs(g2), 1e-12))),
                max_abs=float(np.max(np.abs(g1 - g2))))


# ------------------------------------------------------------------ 单个配置
def run_config(N, T, dt, tag, alpha=None, beta=0.125, keep_A=False, svd_top=50):
    if alpha is None:
        alpha = 1.0 / math.log(N)
    s, ts = points(alpha, beta, T, dt)
    nt = len(ts)
    t0 = time.time()
    sc = 8 if N > 20000 else 16
    A, meta = build_A(N, s, char_block=192, s_chunk=sc)
    t_build = time.time() - t0
    # SVD
    t0 = time.time()
    U, S, Vh = np.linalg.svd(A, full_matrices=False)
    t_svd = time.time() - t0
    mu = dt * S ** 2
    tr = float(np.sum(mu))
    sum2 = float(np.sum(mu ** 2))
    effrank = tr * tr / sum2
    k = min(10, len(mu))
    V10 = Vh[:k, :].conj()          # (10, nch): v_k
    # u_k(s) = sum_chi v_k(chi) g_chi(s) = (1+s) * (A @ v_k)
    U10 = (1.0 + s)[:, None] * (A @ V10.T)      # (npts, 10)
    Ualpha = U10[:nt, :].T                      # (10, nt)
    Ubeta = U10[nt:, :].T
    cv = convention_check(N, s)
    # 交叉校验: A^H A 与 A A^H 的最大特征值
    lam_point = float(np.max(np.linalg.eigvalsh(dt * (A @ A.conj().T))[::-1].real)) if N <= 8002 else None
    rec = dict(tag=tag, N=int(N), alpha=float(alpha), beta=beta, T=T, dt=dt, nt=int(nt),
               nch=int(meta["nch"]), npts=int(meta["npts"]),
               mu=[float(x) for x in mu[:min(50, len(mu))]],
               tr=tr, sum2=sum2, effrank=effrank,
               mu1_over_tr=float(mu[0] / tr),
               cross_point=lam_point, cross_rel=(abs(lam_point - mu[0]) / mu[0]) if lam_point else None,
               t_build=round(t_build, 2), t_svd=round(t_svd, 2),
               convention=cv, wall=round(time.time() - t0, 2))
    suffix = "_a006" if str(tag).startswith("a006") else ""
    fname = f"spec_N{N}_T{T}_dt{dt}{suffix}.npz"
    payload = dict(eigs=np.array(rec["mu"]), V10=V10, Ualpha=Ualpha, Ubeta=Ubeta,
                   mu1=mu[0], tr=tr, sum2=sum2, nch=meta["nch"], npts=meta["npts"],
                   T=T, dt=dt, alpha=alpha, beta=beta, ts=ts)
    if keep_A:
        payload["A"] = A
    np.savez_compressed(os.path.join(DATA, fname), **payload)
    rec["file"] = fname
    print(f"[{tag}] N={N} nch={rec['nch']} npts={rec['npts']} T={T} dt={dt} "
          f"mu1={mu[0]:.6g} mu1/tr={rec['mu1_over_tr']:.4f} effrank={effrank:.3f} "
          f"top10={[f'{x:.5g}' for x in mu[:10]]} "
          f"cross={rec['cross_rel']} conv={cv} build={rec['t_build']}s svd={rec['t_svd']}s",
          flush=True)
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", type=int, default=None)
    ap.add_argument("--T", type=float, default=10.0)
    ap.add_argument("--dt", type=float, default=0.1)
    ap.add_argument("--skip-N30030", action="store_true")
    ap.add_argument("--stab-only", action="store_true")
    args = ap.parse_args()

    if args.stab_only:
        print("== stability only: G1 grid + alpha=0.06 ==", flush=True)
        out = []
        for N in (2986, 4006):
            out.append(run_config(N, 5.0, 0.05, f"G1grid_N{N}", keep_A=False))
        for N in (2986, 4006):
            out.append(run_config(N, 5.0, 0.05, f"a006_N{N}", alpha=0.06, keep_A=False))
        with open(os.path.join(DATA, "spec_summary_stab.json"), "w", encoding="utf-8") as f:
            json.dump(out, f, indent=1, ensure_ascii=False, default=float)
        print("== DONE ==", flush=True)
        return

    # ---------- 主配置：alpha=1/logN, beta=1/8, T=10, dt=0.1 ----------
    Ns = [2986, 4006, 5006, 6002, 8002]
    if not args.skip_N30030:
        Ns.append(30030)
    if args.only:
        Ns = [args.only]
    out = []
    print("== build_spec: primary grid T=10, dt=0.1, alpha=1/logN, beta=1/8 ==", flush=True)
    for N in Ns:
        if N > 20000 and args.only is None and args.skip_N30030:
            continue
        keep = N in (2986, 4006)
        r = run_config(N, args.T, args.dt, f"primary_N{N}", keep_A=keep)
        out.append(r)

    # ---------- G1 配置对照：T=5, dt=0.05（G1 报告的配置） ----------
    if args.only is None:
        print("== stability: G1 grid T=5, dt=0.05 ==", flush=True)
        for N in (2986, 4006):
            r = run_config(N, 5.0, 0.05, f"G1grid_N{N}", keep_A=False)
            out.append(r)
        # ---------- alpha 远离 beta 的对照（轮廓两线退化的检验） ----------
        print("== stability: alpha=0.06, T=5, dt=0.05 (两线分离) ==", flush=True)
        for N in (2986, 4006):
            r = run_config(N, 5.0, 0.05, f"a006_N{N}", alpha=0.06, keep_A=False)
            out.append(r)

    with open(os.path.join(DATA, "spec_summary.json"), "w", encoding="utf-8") as f:
        json.dump(out, f, indent=1, ensure_ascii=False, default=float)
    print("== DONE ==", flush=True)


if __name__ == "__main__":
    main()
