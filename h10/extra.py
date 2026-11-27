"""h10/extra.py -- diagnostics for the dyadic analysis (task-55).

(1) single-lag profile  || M . mask(lag=k) ||   (and for P / -(D+K))
(2) eigenvector decomposition of the top eigenvalues over lag bands (q_b = v^H M_b v)
(3) eigenvector decomposition over t-Fourier band pairs (q_jk = psi_j^H A_jk psi_k)
(4) Toeplitz diagnostics of the raw kernels (before/after the Hardy weight)
(5) 2D Fourier symbol diagonality (Toeplitz-ness) of raw kernels vs operator M
(6) cancellation factor per lag band: ||P_b|| vs ||(D+K)_b|| vs ||T_b||
"""
import sys, os, math, json
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core

LN2 = math.log(2.0)
LAG_BANDS = [(0, 0), (1, 1), (2, 3), (4, 7), (8, 15), (16, 31), (32, 63), (64, 127), (128, 10 ** 9)]


def lagmask(nt, lo, hi):
    i = np.arange(nt)
    d = np.abs(i[:, None] - i[None, :])
    m = ((d >= lo) & (d <= hi)).astype(float)
    return np.block([[m, m], [m, m]])


def toeplitz_proj(X, nt):
    """project each nt x nt line-pair block onto the space of lag-constant matrices."""
    T = np.zeros_like(X)
    D = np.arange(nt)[:, None] - np.arange(nt)[None, :]
    for r in range(2):
        for c in range(2):
            Xb = X[r * nt:(r + 1) * nt, c * nt:(c + 1) * nt]
            Tb = np.zeros_like(Xb)
            for k in range(-(nt - 1), nt):
                m = (D == k)
                Tb[m] = Xb[m].mean()
            T[r * nt:(r + 1) * nt, c * nt:(c + 1) * nt] = Tb
    return T


def toeplitz_resid(X, nt):
    Xb = X
    T = toeplitz_proj(Xb, nt)
    return float(np.linalg.norm(Xb - T) / np.linalg.norm(Xb))


def symbol_diag(X, nt):
    """aa-block 2D symbol, fro^2 fraction on diag xi_out=xi_in."""
    F = np.fft.fft(np.eye(nt), axis=0) / math.sqrt(nt)
    Xb = X[:nt, :nt]
    S = F @ Xb @ F.conj().T
    dg = np.diag(S)
    return float(np.sum(np.abs(dg) ** 2) / np.sum(np.abs(S) ** 2))


def bands_A(N, xi):
    X0 = math.log(N / 2.0); xm = float(np.abs(xi).max())
    K = int(math.ceil((xm - X0) / LN2))
    lab = np.full(len(xi), -1, int)
    edges = [X0 + k * LN2 for k in range(K + 1)]
    for k in range(K):
        a = edges[k]; b = xm + 1.0 if k == K - 1 else edges[k + 1]
        lab[(np.abs(xi) >= a) & (np.abs(xi) < b)] = k
    return X0, K, lab, edges


def run(N, T=10.0, dt=0.1):
    rec = core.load(N, T, dt)
    nt = rec["nt"]; dtt = float(rec["dt"]); ts = rec["ts"]
    M = rec["M"]; MP = rec["MP"]; MD = rec["MD"]; MK = rec["MK"]; MDK = MD + MK
    B, xi = core.adm_basis(float(rec["alpha"]), float(rec["beta"]), ts, dtt)
    X0, K, lab, edges = bands_A(N, xi)
    A = B.conj().T @ M @ B
    nrm = float(rec["norm"]); delta = float(rec["delta"])
    out = dict(N=N, T=T, dt=dtt, norm=nrm, delta=delta, nt=nt)

    # (1) single-lag profile
    kmax = min(64, nt - 1)
    prof = []
    for k in range(kmax + 1):
        mb = M * lagmask(nt, k, k)
        pb = MP * lagmask(nt, k, k)
        db = MDK * lagmask(nt, k, k)
        prof.append(dict(lag=k, T=float(np.linalg.norm(mb, 2)), P=float(np.linalg.norm(pb, 2)),
                         DK=float(np.linalg.norm(db, 2))))
    out["lag_profile"] = prof
    # grouped norms + cancellation factor
    grp = []
    for lo, hi in LAG_BANDS:
        mb = M * lagmask(nt, lo, hi); pb = MP * lagmask(nt, lo, hi); db = MDK * lagmask(nt, lo, hi)
        t_, p_, d_ = float(np.linalg.norm(mb, 2)), float(np.linalg.norm(pb, 2)), float(np.linalg.norm(db, 2))
        grp.append(dict(lo=lo, hi=hi, T=t_, P=p_, DK=d_, cancel=float(min(p_, d_) / t_) if t_ > 0 else None))
    out["lag_groups"] = grp

    # (2)+(3) eigenvector decompositions
    ev, U = np.linalg.eigh(M)
    o = np.argsort(-np.abs(ev))
    vecs = []
    for r in range(3):
        v = U[:, o[r]]; lam = float(ev[o[r]])
        qlag = [float(np.vdot(v, (M * lagmask(nt, lo, hi)) @ v).real) for lo, hi in LAG_BANDS]
        psi = B.conj().T @ v
        idx = [np.where(lab == k)[0] for k in range(-1, K)]
        # q_jk = psi_j^H A_jk psi_k ; sum over all j,k = lam (to adm precision)
        qfreq = {}
        for jj in range(K + 1):
            for kk in range(K + 1):
                val = complex(np.vdot(psi[idx[jj]], A[np.ix_(idx[jj], idx[kk])] @ psi[idx[kk]]))
                if abs(val) > 2e-3:
                    qfreq["%d,%d" % (jj - 1, kk - 1)] = float(val.real)
        vecs.append(dict(k=r, lam=lam, q_lag=qlag, q_lag_sum=float(sum(qlag)),
                         q_lag_frac=[float(x / lam) for x in qlag],
                         q_freq=qfreq, n_qfreq=len(qfreq),
                         q_freq_sum=float(sum(qfreq.values()))))
    out["eig_decomp"] = vecs

    # (4) Toeplitz diagnostics on raw kernels
    den = (1.0 + rec["s"])[:, None] * np.conj(1.0 + rec["s"])[None, :]
    raw = dict(P=rec["MP"] * 0)  # placeholder
    # rebuild raw kernels from saved parts: MP = sym(dt*P/den) -> can't invert sym exactly;
    # rebuild D/K raw kernels directly instead
    out["toeplitz"] = dict(
        M=toeplitz_resid(M, nt), MP=toeplitz_resid(MP, nt), MD=toeplitz_resid(MD, nt),
        MK=toeplitz_resid(MK, nt), MDK=toeplitz_resid(MDK, nt))
    out["symbol_diag"] = dict(
        M=symbol_diag(M, nt), MP=symbol_diag(MP, nt), MD=symbol_diag(MD, nt),
        MK=symbol_diag(MK, nt), MDK=symbol_diag(MDK, nt))
    return out


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--T", type=float, default=10.0)
    ap.add_argument("--Ns", default="2986,14002,30030")
    a = ap.parse_args()
    allr = {}
    for N in [int(x) for x in a.Ns.split(",") if x.strip()]:
        r = run(N, a.T)
        allr[str(N)] = r
        nt = r["nt"]
        print("=" * 100)
        print("N=%d T=%g ||T||=%.6f delta=%.6f nt=%d" % (N, a.T, r["norm"], r["delta"], nt))
        print(" single-lag norms ||T_k|| k=0..20:", np.round([p["T"] for p in r["lag_profile"][:21]], 4))
        print("   P_k  :", np.round([p["P"] for p in r["lag_profile"][:13]], 3))
        print("   DK_k :", np.round([p["DK"] for p in r["lag_profile"][:13]], 3))
        print(" lag groups (lo,hi, ||T||, ||P||, ||DK||, cancel=min(P,DK)/T):")
        for g in r["lag_groups"]:
            print("   [%3d,%3d] T=%.4f P=%.3f DK=%.3f cancel=%s" % (g["lo"], g["hi"], g["T"], g["P"], g["DK"],
                                                                   ("%.1f" % g["cancel"]) if g["cancel"] else "-"))
        for e in r["eig_decomp"]:
            print(" eig k=%d lam=%+.5f  q_lag=%s" % (e["k"], e["lam"], np.round(e["q_lag"], 4)))
            print("    q_lag/lam=%s  sum/lam=%.4f" % (np.round(e["q_lag_frac"], 3), e["q_lag_sum"] / e["lam"]))
            top = sorted(e["q_freq"].items(), key=lambda kv: -abs(kv[1]))[:8]
            print("    top q_jk (band_j,band_k):", [(k, round(v, 3)) for k, v in top], "n=%d sum/lam=%.3f"
                  % (e["n_qfreq"], e["q_freq_sum"] / e["lam"]))
        print(" toeplitz resid frac:", {k: round(v, 3) for k, v in r["toeplitz"].items()})
        print(" symbol fro^2 diag   :", {k: round(v, 4) for k, v in r["symbol_diag"].items()})
    fn = os.path.join(core.DATA, "extra_T%g.json" % a.T)
    json.dump(allr, open(fn, "w"), indent=1)
    print("saved", fn)


if __name__ == "__main__":
    main()
