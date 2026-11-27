#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""h/b/analyze_criteria.py -- 用三条事先定死的判据刻画 P_N Gram 前 10 维相干子空间

输入: h/b/data/spec_N*_T*_dt*.npz (由 h/b/build_spec.py 生成)
输出: h/b/data/criteria.json + 屏幕表格

C1 chi-稀疏性: s_k = 1/sum_j |v_k(j)|^4; 中位数 <=5 PASS, >=15 FAIL
C2 t-频率集中度: u_k(s)=sum_chi v_k(chi) g_chi(s), 对 t 做 Fourier,
   能量落在 |xi| in [logN-0.5, logN+0.5] 的占比; >90% PASS, <60% FAIL
   注意: u_k=(1+s)*(A v_k) 已存为 Ualpha/Ubeta; 每次由 build_spec.py 直接算好.
C3 N-标度: 前 10 个特征值 mu_j(N) 的 log-log 斜率; 所有斜率 in [-0.6,-0.2]
   或都 |slope|<=0.15 视为有规律, 否则 FAIL.
"""
import os, sys, math, json
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for _p in (ROOT, os.path.join(ROOT, "r", "n")):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import ncore as NC       # noqa: E402

DATA = os.path.join(HERE, "data")


def fname(N, T, dt):
    return os.path.join(DATA, f"spec_N{N}_T{T}_dt{dt}.npz")


def load(N, T, dt):
    return np.load(fname(N, T, dt))


# ---------------------------------------------------------------- C1
def c1(V10):
    w = np.abs(V10) ** 2
    s = 1.0 / np.sum(w ** 2, axis=1)
    return s


def c1_verdict(s):
    med = float(np.median(s))
    if med <= 5.0:
        return med, "PASS"
    if med >= 15.0:
        return med, "FAIL"
    return med, "INCONCLUSIVE(5<med<15)"


# ---------------------------------------------------------------- C2
def c2(U, dt, N):
    """U: (10, nt) 复序列; 返回每条 k 的频带能量占比与峰值频率."""
    nt = U.shape[1]
    xi = 2 * np.pi * np.fft.fftfreq(nt, dt)
    lo, hi = math.log(N) - 0.5, math.log(N) + 0.5
    band = (np.abs(xi) >= lo) & (np.abs(xi) <= hi)
    out = []
    for k in range(U.shape[0]):
        E = np.abs(np.fft.fft(U[k])) ** 2
        tot = E.sum()
        out.append(dict(frac=float(E[band].sum() / tot),
                        peak_xi=float(xi[np.argmax(E)]),
                        frac_abs_lt1=float(E[np.abs(xi) < 1].sum() / tot),
                        frac_below=float(E[(np.abs(xi) >= 1) & (np.abs(xi) < lo)].sum() / tot),
                        frac_above=float(E[np.abs(xi) > hi].sum() / tot),
                        nband=int(band.sum()), df=float(xi[1] - xi[0])))
    return out, xi, band


def c2_verdict(fr):
    med = float(np.median(fr))
    if med > 0.90:
        return med, "PASS"
    if med < 0.60:
        return med, "FAIL"
    return med, "INCONCLUSIVE(0.60-0.90)"


# ---------------------------------------------------------------- C3
def c3_slopes(Ns, jmax=10):
    """在给定 N 列表上对 log mu_j 拟合 log N 的斜率（最小二乘）."""
    mus = []
    nchs = []
    for N in Ns:
        d = load(N, 10.0, 0.1)
        mus.append(np.array(d["eigs"][:jmax]) if d["eigs"].size >= jmax
                   else np.pad(d["eigs"], (0, jmax - d["eigs"].size)))
        nchs.append(int(d["nch"]))
    mus = np.array(mus)            # (nN, jmax)
    nchs = np.array(nchs, float)
    x = np.log(np.array(Ns, float))
    slopes = []
    slopes_n = []
    for j in range(jmax):
        y = np.log(mus[:, j])
        c = np.polyfit(x, y, 1)[0]
        c_n = np.polyfit(x, np.log(mus[:, j] / nchs), 1)[0]
        slopes.append(float(c))
        slopes_n.append(float(c_n))
    return mus, nchs, np.array(slopes), np.array(slopes_n)


def c3_verdict(slopes):
    disp = float(np.max(slopes) - np.min(slopes))
    in_win = bool(np.all((slopes >= -0.6) & (slopes <= -0.2)))
    near0 = bool(np.all(np.abs(slopes) <= 0.15))
    signs = np.sign(slopes)
    sign_scatter = bool(np.any(signs > 0) and np.any(signs < 0))
    if in_win:
        return "PASS(window[-0.6,-0.2])", dict(disp=disp, in_win=True, near0=near0, sign_scatter=sign_scatter)
    if near0:
        return "PASS(near 0)", dict(disp=disp, in_win=False, near0=True, sign_scatter=sign_scatter)
    return "FAIL", dict(disp=disp, in_win=False, near0=False, sign_scatter=sign_scatter)


# ---------------------------------------------------------------- 特征刻画（诊断用）
def char_labels_2p(N):
    p = N // 2
    tab = NC.full_char_table(p)
    j = np.arange(1, p, 2)
    chi2 = tab[1::2, 1]
    return j, chi2, tab


def diag_and_diag_stats(N, T=10.0, dt=0.1):
    d = load(N, T, dt)
    V10 = d["V10"]
    nch = int(d["nch"])
    w = np.abs(V10) ** 2
    stats = []
    if "A" in d.files:
        A = d["A"]
        diag = (float(dt) * np.sum(np.abs(A) ** 2, axis=0)).real
        dhat = diag / diag.sum()
        for k in range(V10.shape[0]):
            wk = w[k]
            cosd = float(np.dot(wk, dhat) / math.sqrt(np.dot(wk, wk) * np.dot(dhat, dhat)))
            s = 1.0 / np.sum(wk ** 2)
            # 共轭配对: v[chi_bar] 结构; w 关于 m <-> nch-1-m 对称
            pair_ok = float(np.max(np.abs(wk - wk[::-1])))
            stats.append(dict(k=k + 1, s=float(s), cos_diag=cosd,
                              pair_asym=pair_ok, w=wk, diag=diag))
    return d, V10, nch, stats


def chi2_profile(w, chi2, nbins=12):
    """按 arg chi(2) 分箱，返回归一化质量分布与平坦度、resultant."""
    ph = np.angle(chi2)
    bins = np.linspace(-np.pi, np.pi, nbins + 1)
    idx = np.clip(np.digitize(ph, bins) - 1, 0, nbins - 1)
    prof = np.zeros(nbins)
    for b in range(nbins):
        prof[b] = w[idx == b].sum()
    R = abs(np.sum(w * chi2 / np.abs(chi2))) if np.all(np.abs(chi2) > 0) else float("nan")
    return prof, float(R)


def dirichlet_vectors(N, tab, nmax=200):
    """n 的 chi 向量 u_n[chi]=chi(n)（只对 (n,N)=1 定义；n 为素数幂时用）."""
    p = N // 2
    nch = (p - 1) // 2
    js = np.arange(1, p, 2)
    ns = [n for n in range(2, nmax + 1) if n % 2 == 1]   # 奇 n
    U = np.empty((len(ns), nch), dtype=np.complex128)
    for i, n in enumerate(ns):
        U[i] = tab[js, n % p - 1]
    return np.array(ns), U


def dirichlet_overlaps(N, T=10.0, dt=0.1, nmax=200):
    d = load(N, T, dt)
    V10 = d["V10"]
    p = N // 2
    tab = NC.full_char_table(p)
    js = np.arange(1, p, 2)
    ns = np.array([n for n in range(2, nmax + 1) if n % 2 == 1])
    nch = len(js)
    out = []
    for k in range(V10.shape[0]):
        # d_{k,n} = sum_chi conj(chi(n)) v_k[chi]
        ch = tab[js[:, None], (ns[None, :] % p) - 1]     # (nch, nn)
        dd = np.abs(np.conj(ch).T @ V10[k]) ** 2 / nch   # (nn,)
        order = np.argsort(dd)[::-1]
        out.append(dict(k=k + 1,
                        top=[(int(ns[i]), float(dd[i])) for i in order[:5]],
                        mean=float(dd.mean()), max=float(dd.max())))
    return out


def lowpass_capture(w, M):
    """w 在指标 m 上的低通占比（前 M 个非 DC 余弦模捕获的能量占比）."""
    n = len(w)
    W = np.fft.rfft(w)
    # w 对称 -> 功率集中在 0 与 pi 边缘; 用 cos 基: 只用 real fft 前 M+1
    P = np.abs(W) ** 2
    return float(P[:M + 1].sum() / P.sum())


# ---------------------------------------------------------------- 主流程
def main():
    res = {}
    # ---------- C1/C2 on required N ----------
    c1c2 = {}
    for N in (2986, 4006):
        d = load(N, 10.0, 0.1)
        V10 = d["V10"]
        s = c1(V10)
        f_a, xi, band = c2(d["Ualpha"], 0.1, N)
        f_b, _, _ = c2(d["Ubeta"], 0.1, N)
        fr = [0.5 * (f_a[k]["frac"] + f_b[k]["frac"]) for k in range(10)]
        med, ver = c1_verdict(s)
        med2, ver2 = c2_verdict(fr)
        # 频谱内容诊断：能量加权平均 |xi|、RMS，及 |xi| 分位
        nt = d["Ualpha"].shape[1]
        xi2 = 2 * np.pi * np.fft.fftfreq(nt, 0.1)
        spec = []
        for k in range(10):
            E = np.abs(np.fft.fft(d["Ualpha"][k])) ** 2
            E = E / E.sum()
            mabs = float(np.sum(E * np.abs(xi2)))
            rms = float(np.sqrt(np.sum(E * xi2 ** 2)))
            cdf = np.cumsum(E[np.argsort(np.abs(xi2))])
            args = np.abs(xi2)[np.argsort(np.abs(xi2))]
            q50 = float(args[min(np.searchsorted(cdf, 0.5), len(args) - 1)])
            q90 = float(args[min(np.searchsorted(cdf, 0.9), len(args) - 1)])
            spec.append(dict(mean_abs=float(mabs), rms=float(rms), q50_abs=float(q50),
                             q90_abs=float(q90), peak_xi=float(xi2[np.argmax(E)])))
        c1c2[N] = dict(s=[float(x) for x in s], s_median=med, c1=ver, s_over_nch=float(med / d["nch"]),
                       spec=spec,
                       c2_frac=[float(x) for x in fr],
                       c2_frac_alpha=[f["frac"] for f in f_a],
                       c2_frac_beta=[f["frac"] for f in f_b],
                       c2_median=med2, c2=ver2,
                       c2_detail_alpha=f_a, c2_detail_beta=f_b,
                       nch=int(d["nch"]))
        print(f"N={N}  C1 s_k = {np.round(s,2)}  median={med:.2f} -> {ver}")
        print(f"        C2 frac={np.round(fr,4)} median={med2:.4f} -> {ver2}  (df={f_a[0]['df']:.3f})")
        print(f"        C2 alpha peaks xi = {np.round([f['peak_xi'] for f in f_a],2)}")

    # ---------- C1/C2 稳定性 ----------
    stab = {}
    for (N, T, dt, tag) in [(2986, 5.0, 0.05, "G1grid"), (4006, 5.0, 0.05, "G1grid"),
                            (2986, 5.0, 0.05, "a006"), (4006, 5.0, 0.05, "a006")]:
        suffix = "_a006" if tag == "a006" else ""
        f = os.path.join(DATA, f"spec_N{N}_T{T}_dt{dt}{suffix}.npz")
        if not os.path.exists(f):
            print(f"[stab {tag} N={N}] missing {os.path.basename(f)}")
            continue
        d = np.load(f)
        s = c1(d["V10"])
        fa, _, _ = c2(d["Ualpha"], dt, N)
        fb, _, _ = c2(d["Ubeta"], dt, N)
        fr = [0.5 * (fa[k]["frac"] + fb[k]["frac"]) for k in range(10)]
        stab[f"{tag}_N{N}"] = dict(s_median=float(np.median(s)), c2_median=float(np.median(fr)),
                                   mu1=float(d["mu1"]), effrank=float(d["tr"] ** 2 / d["sum2"]))
        print(f"[stab {tag} N={N}] C1 med={np.median(s):.2f} C2 med={np.median(fr):.4f} "
              f"mu1={float(d['mu1']):.1f}")
    res["stability"] = stab

    # ---------- C3 ----------
    sets = {}
    try:
        mus, nchs, sl, sln = c3_slopes([2986, 4006, 5006, 6002, 8002])
        v, info = c3_verdict(sl)
        sets["2p_2986_8002"] = dict(Ns=[2986, 4006, 5006, 6002, 8002],
                                    mus=mus.tolist(), nch=nchs.tolist(),
                                    slopes=sl.tolist(), slopes_norm=sln.tolist(),
                                    verdict=v, info=info)
        print("C3 2p-family 2986..8002 slopes =", np.round(sl, 3), "->", v)
        print("          normalized (mu/nch) slopes =", np.round(sln, 3))
    except Exception as e:
        print("C3 2p-family unavailable:", e)
    try:
        mus2, nch2, sl2, sln2 = c3_slopes([2986, 4006, 5006, 6002, 8002, 30030])
        v2, info2 = c3_verdict(sl2)
        sets["2p_plus_30030"] = dict(Ns=[2986, 4006, 5006, 6002, 8002, 30030],
                                     mus=mus2.tolist(), nch=nch2.tolist(),
                                     slopes=sl2.tolist(), slopes_norm=sln2.tolist(),
                                     verdict=v2, info=info2)
        print("C3 +30030 slopes =", np.round(sl2, 3), "->", v2)
    except Exception as e:
        print("C3 +30030 unavailable:", e)
    try:
        mus3, nch3, sl3, sln3 = c3_slopes([2986, 4006])
        v3, info3 = c3_verdict(sl3)
        sets["pair_2986_4006"] = dict(Ns=[2986, 4006], mus=mus3.tolist(),
                                      slopes=sl3.tolist(), slopes_norm=sln3.tolist(),
                                      verdict=v3, info=info3)
        print("C3 required pair 2986->4006 slopes =", np.round(sl3, 3), "->", v3)
    except Exception as e:
        print("C3 pair unavailable:", e)
    res["c3"] = sets
    res["c1c2"] = {str(k): v for k, v in c1c2.items()}

    # ---------- 特征刻画诊断 ----------
    diag_out = {}
    for N in (2986, 4006):
        d, V10, nch, stats = diag_and_diag_stats(N)
        j, chi2, tab = char_labels_2p(N)
        profs = []
        for st in stats:
            w = st["w"]
            prof, R = chi2_profile(w, chi2)
            lp = {M: lowpass_capture(w, M) for M in (2, 5, 10)}
            top = np.argsort(w)[::-1][:10]
            profs.append(dict(k=st["k"], s=st["s"], cos_diag=st["cos_diag"],
                              pair_asym=st["pair_asym"], chi2_R=R,
                              chi2_prof=[float(x) for x in prof],
                              lowpass=lp,
                              top=[dict(m=int(m), j=int(2 * m + 1),
                                        chi2=[float(chi2[m].real), float(chi2[m].imag)],
                                        w=float(w[m]), diag_ratio=float(st["diag"][m] / st["diag"].mean()))
                                   for m in top]))
        # Dirichlet-vector 重叠
        try:
            dov = dirichlet_overlaps(N, nmax=200)
        except Exception as e:
            dov = [dict(error=str(e))]
        # 共轭对称性: 在 span(V10) 上 J 的本征结构
        d2 = load(N, 10.0, 0.1)
        V = d2["V10"]
        JV = np.conj(V[:, ::-1])           # (Jv)[m] = conj(v[nch-1-m])
        Msub = V @ JV.conj().T             # 10x10
        evJ = np.linalg.eigvalsh(0.5 * (Msub + Msub.conj().T))
        diag_out[str(N)] = dict(nch=nch, nch_odd=bool(nch % 2),
                                eigen=profs, dirichlet=dov,
                                J_spectrum=[float(x) for x in evJ])
        print(f"[char N={N}] s_k={np.round([p['s'] for p in profs],1)}")
        print(f"           cos_diag={np.round([p['cos_diag'] for p in profs],3)}")
        print(f"           chi2_R={np.round([p['chi2_R'] for p in profs],3)}")
        print(f"           top chi of v1: {[(t['j'], round(t['w'],4)) for t in profs[0]['top'][:6]]}")
        print(f"           dirichlet top(n,overlap) v1: {profs[0].get('k') and dov[0]['top']}")
        print(f"           J spectrum: {np.round(evJ,3)}")
    res["characterization"] = diag_out

    # ---------- 预白化稳健性：相干矩阵 D^{-1/2} G D^{-1/2} 的谱 ----------
    prew = {}
    for N in (2986, 4006):
        d = load(N, 10.0, 0.1)
        A = d["A"]; V10 = d["V10"]; dt0 = float(d["dt"])
        diag = dt0 * np.sum(np.abs(A) ** 2, axis=0).real
        Dm = 1.0 / np.sqrt(diag)
        G = dt0 * (A.conj().T @ A)
        G = 0.5 * (G + G.conj().T)
        C = G * Dm[:, None] * Dm[None, :]
        ev, VC = np.linalg.eigh(C)
        idx = np.argsort(ev)[::-1][:10]
        ev, VC = ev[idx], VC[:, idx].T
        sC = c1(VC)
        sv = np.concatenate([d["alpha"] + 1j * d["ts"], d["beta"] + 1j * d["ts"]])
        U = (1 + sv)[:, None] * (A @ VC.T)
        nt = len(d["ts"]); xic = 2 * np.pi * np.fft.fftfreq(nt, dt0)
        band = (np.abs(xic) >= math.log(N) - 0.5) & (np.abs(xic) <= math.log(N) + 0.5)
        fr = []
        for k in range(10):
            E = (np.abs(np.fft.fft(U[:nt, k])) ** 2 + np.abs(np.fft.fft(U[nt:, k])) ** 2)
            fr.append(float(E[band].sum() / E.sum()))
        ov = np.abs(np.sum(VC.conj() * V10, axis=1)) ** 2
        prew[str(N)] = dict(eigs=[float(x) for x in ev],
                            s_median=float(np.median(sC)), c2_median=float(np.median(fr)),
                            overlap=[float(x) for x in ov])
        print(f"[prewhiten N={N}] C1 med={np.median(sC):.1f} C2 med={np.median(fr):.4f} "
              f"overlap={np.round(ov,3)}")
    res["prewhiten"] = prew

    with open(os.path.join(DATA, "criteria.json"), "w", encoding="utf-8") as f:
        json.dump(res, f, indent=1, ensure_ascii=False, default=float)
    print("== wrote criteria.json ==")


if __name__ == "__main__":
    main()
