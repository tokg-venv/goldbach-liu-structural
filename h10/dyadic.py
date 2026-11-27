"""h10/dyadic.py -- dyadic multi-scale block-norm analysis of T_N (task-55).

Scheme A (t-Fourier / vector-side, orthogonal projections):
    admissible band-limited basis B (one Euclidean-orthonormal vector per t-FFT bin xi_k);
    bands: L = {|xi| < log(N/2)}, band k = {log(N/2)+k ln2 <= |xi| < log(N/2)+(k+1) ln2};
    block norm  ||Pi_j T Pi_k|| = sigma_max( (B^H M B)[idx_j, idx_k] ).
    Since T's leading eigenvectors are admissible, A := B^H M B carries ~||T||; the
    non-admissible leakage is measured explicitly and added to the final bound.

Scheme B (Im w / kernel-side):
    w = s + conj(z) => Im w = t_i - t_j = lag.  D_N and K_N depend on w only.
    Decompose the kernel by dyadic bands of |lag| (integer lattice): M = sum_b M_b.
    Operator norms ||M_b|| = sigma_max(M_b) (valid triangle-inequality sum bound).

Usage: ./.venv/bin/python h10/dyadic.py [--T 10] [--Ns 2986,14002,30030]
"""
import sys, os, math, json, argparse
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core

LN2 = math.log(2.0)


# ---------------------------------------------------------------- Scheme A
def bands_A(N, xi, Kmax=None):
    """Band labels: -1 = collapse band |xi|<log(N/2); 0..K-1 = dyadic slabs above it.
    Last slab is widened to cover |xi| up to Nyquist.  Returns X0, K, lab, edges."""
    X0 = math.log(N / 2.0)
    xm = float(np.abs(xi).max())
    K = int(math.ceil((xm - X0) / LN2)) if Kmax is None else Kmax
    lab = np.full(len(xi), -1, int)
    edges = [X0 + k * LN2 for k in range(K + 1)]
    for k in range(K):
        a = edges[k]
        b = xm + 1.0 if k == K - 1 else edges[k + 1]
        lab[(np.abs(xi) >= a) & (np.abs(xi) < b)] = k
    return X0, K, lab, edges


def block_table(X, B, lab, K):
    """BN[j,k] = sigma_max of the (out-band j, in-band k) block of B^H X B; index 0 = L."""
    A = B.conj().T @ X @ B
    idx = [np.where(lab == k)[0] for k in range(-1, K)]
    BN = np.zeros((K + 1, K + 1))
    for jj in range(K + 1):
        for kk in range(K + 1):
            sub = A[np.ix_(idx[jj], idx[kk])]
            if sub.size:
                BN[jj, kk] = np.linalg.svd(sub, compute_uv=False)[0]
    return A, BN, idx


def summary_A(BN, nrm, delta):
    S = float(BN.sum())
    W = BN  # symmetric nonneg
    rho = float(np.abs(np.linalg.eigvalsh(0.5 * (W + W.T))).max())
    rowmax = float(BN.sum(1).max()); colmax = float(BN.sum(0).max())
    schur = math.sqrt(rowmax * colmax)
    top = np.sort(BN.ravel())[::-1]
    cum = np.cumsum(top) / S
    K1 = BN.shape[0] - 1
    diag = np.array([BN[k, k] for k in range(K1 + 1)])
    coup = {}
    for d in range(1, min(K1 + 1, 12)):
        vals = [BN[j, k] for j in range(K1 + 1) for k in range(K1 + 1) if abs(j - k) == d]
        coup[d] = float(max(vals)) if vals else 0.0
    return dict(sum=S, sum_over_norm=S / nrm, sum_over_delta=S / delta,
                rowmax=rowmax, colmax=colmax, schur=schur,
                schur_over_norm=schur / nrm, schur_over_delta=schur / delta,
                rhoW=rho, rhoW_over_delta=rho / delta,
                top1=float(top[0]), top3=float(top[:3].sum()), top5=float(top[:5].sum()),
                top3_share=float(cum[2]), top5_share=float(cum[4]),
                top3_over_norm=float(top[:3].sum() / nrm),
                nblocks=int(BN.size),
                diag=diag.tolist(), coupling=coup,
                cum=[float(cum[m]) for m in (0, 2, 4, 9, 19, 49, 99, 199, 399, 799) if m < len(cum)])


def leakage(M, B):
    """non-admissible leakage: M = [[A,C],[C^H,F]] in (B, B_perp).   rc = ||C||, rf = ||F||."""
    n, r = B.shape
    # orthonormal complement via SVD of B (B already orthonormal => complement from QR of [B, I])
    Q, _ = np.linalg.qr(np.hstack([B, np.eye(n, dtype=complex)]))
    Bp = Q[:, r:]
    C = B.conj().T @ M @ Bp
    F = Bp.conj().T @ M @ Bp
    return (float(np.linalg.norm(C, 2)), float(np.linalg.norm(F, 2)),
            float(np.abs(Bp.conj().T @ Bp - np.eye(n - r)).max()))


def eigen_profiles(M, B, lab, K, nvec=5):
    ev, U = np.linalg.eigh(M)
    o = np.argsort(-np.abs(ev))
    out = []
    for r in range(min(nvec, len(ev))):
        v = U[:, o[r]]
        psi = B.conj().T @ v
        e = np.abs(psi) ** 2
        tot = float(e.sum())
        frac = {str(k): float(e[lab == k].sum() / tot) for k in range(-1, K)}
        out.append(dict(lam=float(ev[o[r]]), adm_frac=float(tot / float(np.vdot(v, v).real)),
                        band_frac=frac))
    return out


# ---------------------------------------------------------------- Scheme B
LAG_BANDS = [(0, 0), (1, 1), (2, 3), (4, 7), (8, 15), (16, 31), (32, 63), (64, 127), (128, 10 ** 9)]


def lag_mask(nt, lo, hi):
    i = np.arange(nt)
    d = np.abs(i[:, None] - i[None, :])
    m = ((d >= lo) & (d <= hi)).astype(float)
    return np.block([[m, m], [m, m]])


def lag_table(X, nt):
    out = []
    for lo, hi in LAG_BANDS:
        Xb = X * lag_mask(nt, lo, hi)
        out.append(float(np.linalg.norm(Xb, 2)))
    return out


def toeplitzness(X, nt):
    """Frobenius fraction of the 'non-Toeplitz' part, per line pair (aa block).
    For a block that is constant on diagonals (Toeplitz) the residual is 0."""
    res = {}
    for nm, (r, c) in (("aa", (0, 0)), ("ab", (0, 1)), ("bb", (1, 1))):
        Xb = X[r * nt:(r + 1) * nt, c * nt:(c + 1) * nt]
        T = np.zeros_like(Xb)
        for k in range(-(nt - 1), nt):
            d = np.diagonal(Xb, k)
            T += np.diag(np.full(len(d), d.mean()), k) if False else 0
        # faster: constant-on-diagonal projection via shifts
        T = np.zeros_like(Xb)
        idx = np.arange(nt)
        D = idx[:, None] - idx[None, :]
        for k in range(-(nt - 1), nt):
            m = (D == k)
            T[m] = Xb[m].mean()
        nX = float(np.linalg.norm(Xb)); nR = float(np.linalg.norm(Xb - T))
        res[nm] = dict(non_toeplitz_fro=float(nR / nX) if nX > 0 else 0.0)
    return res


def symbol_diagonality(X, nt):
    """2D Fourier symbol of the aa block (t-grid orthonormal modes); Frobenius fraction on
    the diagonal xi_out = xi_in (a Toeplitz operator is exactly diagonal there)."""
    F = np.fft.fft(np.eye(nt), axis=0) / math.sqrt(nt)
    Xb = X[:nt, :nt]
    S = F @ Xb @ F.conj().T
    dg = np.diag(S)
    tot = float(np.sum(np.abs(S) ** 2))
    return dict(fro2_diag_frac=float(np.sum(np.abs(dg) ** 2) / tot),
                fro2_offdiag_frac=float(1.0 - np.sum(np.abs(dg) ** 2) / tot),
                fro=float(np.linalg.norm(S)), maxS=float(np.abs(S).max()))


# ---------------------------------------------------------------- driver
def analyse(N, T, dt):
    rec = core.load(N, T, dt)
    nt = rec["nt"]; dt = float(rec["dt"]); ts = rec["ts"]
    B, xi = core.adm_basis(float(rec["alpha"]), float(rec["beta"]), ts, dt)
    X0, K, lab, edges = bands_A(N, xi)
    X = {k: rec[k] for k in ("M", "MP", "MD", "MK")}
    X["MDK"] = X["MD"] + X["MK"]
    nrm = float(rec["norm"]); delta = float(rec["delta"])
    res = dict(N=N, T=T, dt=dt, nt=nt, n=2 * nt, delta=delta, norm=nrm,
               X0=X0, K=K, edges=edges[:3] + ["..."], bins={str(k): int(np.sum(lab == k)) for k in range(-1, K)},
               nlow=int(np.sum(lab == -1)), nhigh=int(np.sum(lab >= 0)),
               schemeA={}, schemeB={}, toeplitz={}, symbol={})
    for nm in ("M", "MP", "MD", "MK", "MDK"):
        A, BN, idx = block_table(X[nm], B, lab, K)
        if nm == "M":
            res["schemeA"]["A_norm"] = float(np.abs(np.linalg.eigvalsh(0.5 * (A + A.conj().T))).max())
            res["schemeA"]["BN"] = BN.tolist()
            res["schemeA"]["summary"] = summary_A(BN, nrm, delta)
            # sanity vs h2/b 2-block values
            iL = np.where(lab == -1)[0]; iH = np.where(lab >= 0)[0]
            sv = lambda sub: float(np.linalg.svd(sub, compute_uv=False)[0]) if sub.size else 0.0
            res["schemeA"]["two_block_check"] = dict(
                LL=sv(A[np.ix_(iL, iL)]), HH=sv(A[np.ix_(iH, iH)]), LH=sv(A[np.ix_(iL, iH)]))
            res["schemeA"]["leak_C"], res["schemeA"]["leak_F"], res["schemeA"]["Bperp_orth"] = leakage(X[nm], B)
            res["schemeA"]["eigs"] = eigen_profiles(X[nm], B, lab, K, nvec=5)
            BNh = BN[1:, 1:]
            res["schemeA"]["highhigh"] = dict(norm=float(np.linalg.svd(A[np.ix_(iH, iH)], compute_uv=False)[0]),
                                              sum=float(BNh.sum()), ratio=float(BNh.sum() / np.linalg.svd(A[np.ix_(iH, iH)], compute_uv=False)[0]),
                                              top3_share=float(np.sort(BNh.ravel())[::-1][:3].sum() / BNh.sum()))
            res["schemeA"]["low_row"] = BN[0, :].tolist()
        else:
            res["schemeA"][nm] = dict(summary=summary_A(BN, nrm, delta), BN=BN.tolist())
        # scheme B (lag bands), same matrix
        res["schemeB"][nm] = lag_table(X[nm], nt)
        res["toeplitz"][nm] = toeplitzness(X[nm], nt)
        res["symbol"][nm] = symbol_diagonality(X[nm], nt)
    SB = res["schemeB"]
    for nm in SB:
        v = np.array(SB[nm]); s = float(v.sum())
        res["schemeB"][nm] = dict(bands=[list(b) for b in LAG_BANDS], norms=v.tolist(),
                                  sum=s, sum_over_norm=s / nrm, sum_over_delta=s / delta,
                                  top1=float(v.max()), top1_share=float(v.max() / s),
                                  top2_share=float(np.sort(v)[::-1][:2].sum() / s),
                                  top3_share=float(np.sort(v)[::-1][:3].sum() / s))
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--T", type=float, default=10.0)
    ap.add_argument("--Ns", default="2986,14002,30030")
    ap.add_argument("--out", default=None)
    a = ap.parse_args()
    Ns = [int(x) for x in a.Ns.split(",") if x.strip()]
    allres = {}
    for N in Ns:
        r = analyse(N, a.T, 0.1)
        allres[str(N)] = r
        s = r["schemeA"]["summary"]
        print("=" * 100)
        print("N=%d T=%g  ||T||=%.6f delta=%.6f  K=%d bands (+L), bins L=%d high=%d"
              % (N, a.T, r["norm"], r["delta"], r["K"], r["nlow"], r["nhigh"]))
        print("schemeA two-block check (h2/b: LL=0.0151 HH=0.3783 LH=0.5055):", r["schemeA"]["two_block_check"])
        print("schemeA: ||A||=%.6f leakC=%.2e leakF=%.2e | SUM=%.3f (=%.2f*||T||, %.1f*delta) rowmax=%.3f schur=%.3f(%.2f*delta) rhoW=%.3f(%.2f*delta)"
              % (r["schemeA"]["A_norm"], r["schemeA"]["leak_C"], r["schemeA"]["leak_F"], s["sum"], s["sum_over_norm"],
                 s["sum_over_delta"], s["rowmax"], s["schur"], s["schur_over_delta"], s["rhoW"], s["rhoW_over_delta"]))
        print("  top3 blocks = %.3f = %.1f%% of sum, %.1f%% of ||T|| ; cumulative top-m share %s"
              % (s["top3"], 100 * s["top3_share"], 100 * s["top3_over_norm"], [round(x, 3) for x in s["cum"]]))
        print("  diag blocks:", np.round(s["diag"], 4))
        print("  max|j-k|=d :", {d: round(v, 4) for d, v in s["coupling"].items()})
        for nm in ("M", "MP", "MDK"):
            sb = r["schemeB"][nm]
            print("  schemeB[%s] lag norms:" % nm, np.round(sb["norms"], 4),
                  "| sum=%.3f (%.2f*||T||, %.1f*delta) top1=%.0f%% top3=%.0f%%"
                  % (sb["sum"], sb["sum_over_norm"], sb["sum_over_delta"], 100 * sb["top1_share"], 100 * sb["top3_share"]))
        print("  toeplitz residual fro frac (aa block):", {k: round(v["aa"]["non_toeplitz_fro"], 3) for k, v in r["toeplitz"].items()})
        print("  symbol fro^2 on diag xi_out=xi_in (aa):", {k: round(v["fro2_diag_frac"], 4) for k, v in r["symbol"].items()})
        e0 = r["schemeA"]["eigs"][0]
        print("  TOP eigenvector: lam=%.5f adm=%.5f band frac:" % (e0["lam"], e0["adm_frac"]),
              {k: round(v, 3) for k, v in e0["band_frac"].items() if v > 0.005})
        for e in r["schemeA"]["eigs"][1:3]:
            print("    eig lam=%+.4f adm=%.4f band frac:" % (e["lam"], e["adm_frac"]),
                  {k: round(v, 3) for k, v in e["band_frac"].items() if v > 0.01})
    fn = a.out or os.path.join(core.DATA, "dyadic_T%g.json" % a.T)
    json.dump(allres, open(fn, "w"), indent=1)
    print("saved", fn)


if __name__ == "__main__":
    main()
