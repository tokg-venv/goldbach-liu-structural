#!/usr/bin/env python
# -*- coding: utf-8 -*-
"""
sprint/S2/ritz.py -- 高维 Rayleigh-Ritz 检验向量能否捕获 ||T_N|| 顶方向？

构造（只读引用 sprint/F/decompose.build，ll_core，certify/riesz_f）：
    M_ij = dt * E_N(s_i, zbar_j) / ((1+s_i)(1+zbar_j)),  E = P - D - K,
双线 s = [alpha+it] U [beta+it]，||T_N|| = max|eig(M)|（离散口径，dt 已吸收）。

检验向量族：
  (A) Krylov:  span{ v, Mv, ..., M^{K-1} v }，v = 随机 / 论文 v_N
      —— 任一 K 维子空间能逼近顶特征的"最优"诊断（上界式）。
  (B) 显式频带边缘窗:  h_j(s_i) = exp(-((t_i - t0_j)/w)^2)，t0_j 铺满 [-T,T]
      —— 对应 D/F 路"频带窗口"低维可算术化基。

Ritz 值 = eigvalsh((Q^H M Q))，Q = 正交化基（Gram 已吸收）。
记录 ratio(K) = max|Ritz| / ||T||，K in {2,4,8,16,32,64,128}。

用法： ./.venv/bin/python sprint/S2/ritz.py        （完整，写 ritz.json）
       ./.venv/bin/python sprint/S2/ritz.py --quick （冒烟，仅 N=2986，n 缩小）
禁止装包；只写 sprint/S2/。
"""
import os, sys, math, time, json, argparse, resource
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for p in (ROOT, os.path.join(ROOT, "sprint", "F"),
          os.path.join(ROOT, "r", "n"), os.path.join(ROOT, "s", "c"),
          os.path.join(ROOT, "certify")):
    if p not in sys.path:
        sys.path.insert(0, p)

import decompose as DEC          # sprint/F/decompose.py
import ll_core as LC
import riesz_f as RF

OUTDIR = os.path.dirname(os.path.abspath(__file__))
K_LIST = [2, 4, 8, 16, 32, 64, 128]


def peak_mb():
    """峰值 RSS（macOS resource 以字节计）。"""
    try:
        return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1024.0 ** 2)
    except Exception:
        return float("nan")


def build_operator(N, T, dt):
    alpha = 1.0 / math.log(N)
    t0 = time.time()
    d = DEC.build(N, alpha, 0.125, T=T, dt=dt, want_parts=False)
    M = d["M"]
    ev = np.linalg.eigvalsh(M)
    normT = float(max(abs(ev.min()), abs(ev.max())))
    out = dict(N=N, alpha=alpha, beta=0.125, T=T, dt=dt, n=d["n"],
               herm=d["herm"], build_s=time.time() - t0,
               normT=normT, lam_true_max=float(ev.max()),
               lam_true_min=float(ev.min()),
               SN=float(d["SN"]), phiN=float(d["phiN"]),
               M=M, s=d["s"], ts=d["ts"])
    return out


def ritz_values(M, V):
    """子空间 span(V) 的 Ritz 值（升序）。用 SVD 截断条件数>1e11 的近依赖方向。"""
    U, sv, _ = np.linalg.svd(np.asarray(V, dtype=np.complex128), full_matrices=False)
    keep = sv > 1e-11 * sv[0]
    U = U[:, keep]
    R = U.conj().T @ M @ U
    R = 0.5 * (R + R.conj().T)
    return np.linalg.eigvalsh(R)


def summarize_ritz(ev, normT):
    lo, hi = float(ev[0]), float(ev[-1])
    return dict(lam_top=hi, lam_bot=lo,
                ratio_top=hi / normT,
                ratio_abs=max(abs(hi), abs(lo)) / normT)


def krylov_basis(M, v0, Kmax):
    """全重正交化 Lanczos，返回 (n, Kmax) 正交基（张成 v0 的 Krylov 子空间）。"""
    n = M.shape[0]
    Q = np.zeros((n, Kmax), dtype=np.complex128)
    q = np.asarray(v0, dtype=np.complex128).copy()
    q /= np.linalg.norm(q)
    Q[:, 0] = q
    for k in range(1, Kmax):
        w = M @ Q[:, k - 1]
        for _ in range(2):                       # 两次全重正交，抑制向已生成方向的泄漏
            w -= Q[:, :k] @ (Q[:, :k].conj().T @ w)
        nw = np.linalg.norm(w)
        if nw < 1e-13:                           # 极端情形：Krylov 子空间饱和
            Q[:, k] = Q[:, k - 1] * 0
            break
        Q[:, k] = w / nw
    return Q


def curve(M, basis, normT, K_list=K_LIST):
    """basis: (n,Kmax) 数组（取前 K 列）或 callable(K)->(n,K)（按 K 重新铺满参数范围）。"""
    rows = []
    for K in K_list:
        t0 = time.time()
        V = basis(K) if callable(basis) else basis[:, :K]
        ev = ritz_values(M, V)
        r = summarize_ritz(ev, normT)
        r.update(K=K, time_s=time.time() - t0)
        rows.append(r)
    return rows


def gauss_window_basis(s, wfrac=0.35, Kmax=128):
    """频带边缘窗显式基：h_j(s_i)=exp(-((t_i-t0_j)/w)^2)，t0_j 铺满 [-T,T]。
    对双线全部 n 个格点（s.imag）逐点定义，故 V 为 (n, Kmax)。"""
    t = np.imag(s)
    T = float(np.max(np.abs(t)))
    w = wfrac * T / 8.0                          # 固定绝对宽度 ~ wfrac*T/8
    t0s = np.linspace(-T, T, Kmax)
    V = np.exp(-((t[None, :] - t0s[:, None]) / w) ** 2).T   # (n, Kmax)
    return np.asarray(V, dtype=np.complex128)


def tau_gauss_basis(s, N, sigma, Kmax=128):
    """显式 τ-高斯 bump 基（带载频，可算术化）：
       h_j(s) = exp(s*tau_j + s^2 sigma^2/4)，tau_j 铺满 [-(logN+4), 2]。
    这是 D 路「不同中心 τ0 的高斯 bump」的标准解析形式（riesz_f.Gaussian）。"""
    logN = math.log(N)
    taus = np.linspace(-(logN + 4.0), 2.0, Kmax)
    V = np.column_stack([np.exp(s * tau + s * s * sigma * sigma / 4.0) for tau in taus])
    return V


def fourier_band_basis(s, Omega=10.0, Kmax=128):
    """显式频带 Fourier 基 h_k(s)=exp(i*omega_k*t)，omega_k 铺满 [-Omega,Omega]。"""
    t = np.imag(s)
    ws = np.linspace(-Omega, Omega, Kmax)
    return np.exp(1j * np.outer(t, ws))


def paper_vector(s, N, alpha, beta, ngl=400):
    return RF.v_fun(RF.GFun(), s, N, alpha, beta, ngl=ngl)


def weak_S_threshold(N, SN, delta=None, h=None):
    """返回 (delta, h, eta, thr_abs, thr_ratio_bar): 弱 (S) 阈值 𝔖/(2h sqrt(1-eta))。
    h=None 时取最大可允许 h（eta=1/4，即最紧 (S)）。"""
    logN = math.log(N)
    if delta is None:
        delta = math.sqrt(SN / N) * logN ** 1.5
    hmax = 0.5 * math.sqrt(N * SN) / logN ** 1.5
    if h is None:
        h = hmax
    eta = h * h * logN ** 3 / (N * SN)
    eta = min(eta, 0.25)
    thr = SN / (2.0 * h * math.sqrt(1.0 - eta))
    return dict(delta=delta, h=h, hmax=hmax, h_loglog=math.log(logN),
                eta=eta, thr_abs=thr, thr_over_delta=thr / delta)


def extrapolate(rows, normT):
    """拟合 gap(K)=||T||-lam_top(K) 的幂律/指数衰减，外推达 ratio=1-eps 所需 K。"""
    Ks = np.array([r["K"] for r in rows], dtype=float)
    gap = np.array([max(normT - r["lam_top"], 1e-12) for r in rows])
    # 只取尾部 3 个最大 K、且 gap>机器精度 的点做拟合
    sel = np.where(gap > 1e-10)[0][-3:]
    if len(sel) < 3:
        return dict(note="gap 已到机器精度，无法外推")
    k, g = Ks[sel], gap[sel]
    # 幂律 gap = A K^{-a}
    lc, lg = np.log(k), np.log(g)
    a, logA = np.polyfit(lc, lg, 1)
    A = math.exp(logA) if -logA < 700 else float("inf")
    # 指数 gap = B exp(-c K): 线性拟合 log g ~ K
    c_exp, logB = np.polyfit(k, lg, 1)
    c_exp = -c_exp
    out = dict(power_a=float(-a), power_A=float(A), exp_c=float(c_exp))
    for eps in (0.01, 0.05):
        tgt = eps * normT
        kp = (A / tgt) ** (1.0 / (-a)) if a < 0 and np.isfinite(A) else float("inf")
        ke = math.log(max(float(np.exp(logB)), tgt) / tgt) / c_exp if c_exp > 0 else float("inf")
        out["K_for_%.0f%%_power" % ((1 - eps) * 100)] = float(kp)
        out["K_for_%.0f%%_exp" % ((1 - eps) * 100)] = float(ke)
    return out


def run(N, T, dt, quick=False):
    res = dict(N=N, T=T, dt=dt)
    op = build_operator(N, T, dt)
    for k in ("alpha", "beta", "n", "herm", "build_s", "normT",
              "lam_true_max", "lam_true_min", "SN", "phiN"):
        res[k] = op[k]
    M, s, ts, normT = op["M"], op["s"], op["ts"], op["normT"]
    K_list = [2, 4, 8, 16, 32] if quick else K_LIST
    Kmax = max(K_list)

    # --- (A1) Krylov, 随机起点 ---
    rng = np.random.default_rng(20261125)
    v_rand = rng.standard_normal(M.shape[0]) + 1j * rng.standard_normal(M.shape[0])
    Qr = krylov_basis(M, v_rand, Kmax)
    res["krylov_random"] = curve(M, Qr, normT, K_list)

    # --- (A2) Krylov, 论文 v_N 起点 ---
    vp = paper_vector(s, N, op["alpha"], op["beta"])
    Qp = krylov_basis(M, vp, Kmax)
    res["krylov_paper_vN"] = curve(M, Qp, normT, K_list)

    # --- (B) 显式频带边缘高斯窗基（无载频，t 窗口） ---
    res["explicit_gauss_window"] = curve(M, lambda K: gauss_window_basis(s, Kmax=K),
                                         normT, K_list)

    # --- (C) 显式 τ-高斯 bump 基（带载频，可调 σ） ---
    for sig in (0.3, 0.8):
        res["explicit_tau_gauss_sigma%.1f" % sig] = curve(
            M, lambda K, sg=sig: tau_gauss_basis(s, N, sg, Kmax=K), normT, K_list)

    # --- (D) 显式 Fourier 频带基 ---
    res["explicit_fourier_band"] = curve(
        M, lambda K: fourier_band_basis(s, Omega=10.0, Kmax=K), normT, K_list)

    # --- 网格细化稳健性（仅 N=2986，非 quick） ---
    if not quick and N == 2986:
        refine = {}
        for (TT, dd) in [(10.0, 0.05), (20.0, 0.1)]:
            op2 = build_operator(N, TT, dd)
            M2, nT2 = op2["M"], op2["normT"]
            vr = rng.standard_normal(M2.shape[0]) + 1j * rng.standard_normal(M2.shape[0])
            Q2 = krylov_basis(M2, vr, 32)
            ev2 = np.linalg.eigvalsh(M2)
            refine["T%.0f_dt%.2f" % (TT, dd)] = dict(
                n=op2["n"], normT=nT2, gap_top=float(ev2[-1] - np.sort(ev2)[-2]),
                krylov={str(K): summarize_ritz(ritz_values(M2, Q2[:, :K]), nT2)["ratio_top"]
                        for K in (4, 8, 16, 32)},
                explicit_gauss={str(K): summarize_ritz(
                    ritz_values(M2, gauss_window_basis(op2["s"], Kmax=K)),
                    nT2)["ratio_top"] for K in (32, 64, 128)})
        res["grid_refinement"] = refine

    res["extrapolate_krylov_random"] = extrapolate(res["krylov_random"], normT)
    for fam in ("explicit_gauss_window", "explicit_tau_gauss_sigma0.3",
                "explicit_tau_gauss_sigma0.8", "explicit_fourier_band"):
        res["extrapolate_" + fam] = extrapolate(res[fam], normT)
    res["weak_S"] = dict(
        tight=weak_S_threshold(N, op["SN"]),
        slow_h=weak_S_threshold(N, op["SN"], h=math.log(math.log(N))),
    )
    res["thr_ratio_needed_tight"] = res["weak_S"]["tight"]["thr_abs"] / normT
    res["peak_mem_mb"] = peak_mb()
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    args = ap.parse_args()
    t_start = time.time()
    out = dict(meta=dict(date="2026-11-25", version="s2-ritz-v1",
                         quick=bool(args.quick)))
    Ns = [2986] if args.quick else [2986, 30030]
    for N in Ns:
        print(f"[S2] N={N} ...", flush=True)
        r = run(N, 10.0, 0.1, quick=args.quick)
        out["N%d" % N] = r
        print(f"  normT={r['normT']:.6f} build={r['build_s']:.1f}s "
              f"K32={[x for x in r['krylov_random'] if x['K']==32] or 'skip'} "
              f"peak={r['peak_mem_mb']:.0f}MB", flush=True)
    out["meta"]["total_s"] = time.time() - t_start
    out["meta"]["peak_mem_mb"] = peak_mb()
    path = os.path.join(OUTDIR, "ritz.json")
    with open(path, "w") as f:
        json.dump(out, f, indent=1)
    print(f"[S2] wrote {path}  total={out['meta']['total_s']:.1f}s  peak={peak_mb():.0f}MB")


if __name__ == "__main__":
    main()
