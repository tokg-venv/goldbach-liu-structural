"""s3/nullmodel.py -- Is cbar = ||T_N||/delta_N a *generic* (random-orientation) quantity?

Null model: keep the spectrum of P_N = (2/phi) g g^dag EXACTLY, and also keep
W := D_N + K_N exactly, but replace the relative orientation of P by a Haar-random
unitary: P_rand = Q Lambda Q^dag. Then T_rand = M(P_rand - W) and ||T_rand|| is sampled.
This isolates "how special is the accidental alignment between P and (D+K)".

Run:  ./.venv/bin/python s3/nullmodel.py  --Ns 2986,6002 --draws 200
"""
import sys, os, math, json, time, argparse
import numpy as np
from scipy.special import gamma as GAM

ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT, "sprint", "C"), os.path.join(ROOT, "s", "c"), os.path.join(ROOT, "r", "n")]:
    sys.path.insert(0, d)
import ll_core as LC
import scan2p as SC

OUT = os.path.join(ROOT, "s3", "out"); os.makedirs(OUT, exist_ok=True)

def build(N, dt=0.1, T=10.0, beta=SC.BETA):
    t0 = time.time()
    alpha = 1.0 / math.log(N)
    ts = np.arange(-T, T + 1e-9, dt); nt = len(ts)
    s = np.concatenate([alpha + 1j * ts, beta + 1j * ts]); n = len(s)
    SN = LC.S_ser(N)
    ci = SC.char_data(N)
    g, phiN = SC.g_matrix(N, s, charinfo=ci)
    W0 = s[:, None] + s.conj()[None, :]
    uw, inv = np.unique(np.round(W0.real, 9) + 1j * np.round(W0.imag, 9), return_inverse=True)
    idx = inv.reshape(W0.shape)
    Dv, PNv, Zv = SC.pieces_fast(uw, N)
    baseW = (N ** (-uw)) * SN * Zv * PNv
    G1 = baseW * GAM(uw); G2 = baseW / GAM(1.0 - uw)
    Dm = Dv[idx]; g1 = G1[idx]; g2 = G2[idx]
    A1 = GAM(0.5 - s); B1 = 1.0 / GAM(0.5 + s)
    C1 = np.conj(B1); D1 = np.conj(A1)
    K = g1 * (A1[:, None] * C1[None, :] + B1[:, None] * D1[None, :]) - g2 * (A1[:, None] * D1[None, :])
    W = Dm + K
    P = (2.0 / phiN) * (g @ g.conj().T)
    lam, U = np.linalg.eigh(P)
    lam = lam[::-1]; U = U[:, ::-1]
    den = (1.0 + s)[:, None] * np.conj(1.0 + s)[None, :]
    def opnorm_of(res):
        M = dt * res / den
        M = 0.5 * (M + M.conj().T)
        ev = np.linalg.eigvalsh(M)
        return float(np.abs(ev).max()), np.sort(np.abs(ev))[::-1][:5]
    n_obs, ev_obs = opnorm_of(P - W)
    delta = math.sqrt(SN / N) * math.log(N) ** 1.5
    rec = dict(N=N, dt=dt, T=T, SN=SN, phiN=phiN, n=int(n), nch=g.shape[1],
               delta=delta, norm_obs=n_obs, c_obs=n_obs / delta,
               ev_obs=ev_obs.tolist(),
               lam_top=lam[:8].tolist(), lam_sum=float(lam.sum()),
               nP=float(np.linalg.norm(P, 2)), nW=float(np.linalg.norm(W, 2)),
               build_secs=time.time() - t0, g=g, W=W, lam=lam, U=U, den=den, dtv=dt)
    return rec

def null_draws(rec, draws, seed=12345):
    rng = np.random.default_rng(seed)
    N = rec["N"]; n = rec["n"]; lam = rec["lam"]; W = rec["W"]; den = rec["den"]; dt = rec["dtv"]
    Lam = np.diag(lam)
    norms = []; top5 = []
    for it in range(draws):
        A = rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))
        Q, R = np.linalg.qr(A)
        dg = np.diag(R); ph = dg / np.abs(dg)
        Q = Q * ph[None, :]
        Pr = Q @ Lam @ Q.conj().T
        M = dt * (Pr - W) / den
        M = 0.5 * (M + M.conj().T)
        ev = np.linalg.eigvalsh(M)
        eva = np.sort(np.abs(ev))[::-1]
        norms.append(float(eva[0])); top5.append(eva[:5].tolist())
    return dict(norms=norms, top5=top5)

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--Ns", default="2986,6002")
    ap.add_argument("--draws", type=int, default=200)
    a = ap.parse_args()
    Ns = [int(x) for x in a.Ns.split(",") if x.strip()]
    allout = {}
    for N in Ns:
        t0 = time.time()
        rec = build(N)
        print("N=%d built: c_obs=%.4f nP=%.2f nW=%.2f lam_max=%.3f tr=%.1f (%.1fs)" %
              (N, rec["c_obs"], rec["nP"], rec["nW"], rec["lam"][0], rec["lam_sum"], rec["build_secs"]), flush=True)
        nd = null_draws(rec, a.draws)
        arr = np.array(nd["norms"]); cn = arr / rec["delta"]
        rank = float((cn < rec["c_obs"]).mean())
        out = dict(N=N, delta=rec["delta"], c_obs=rec["c_obs"], norm_obs=rec["norm_obs"],
                   ev_obs=rec["ev_obs"], lam_top=rec["lam_top"], lam_sum=rec["lam_sum"],
                   nP=rec["nP"], nW=rec["nW"],
                   null_mean=float(arr.mean()), null_std=float(arr.std(ddof=1)),
                   null_c_mean=float(cn.mean()), null_c_std=float(cn.std(ddof=1)),
                   null_c_q=[float(x) for x in np.quantile(cn, [0.01, 0.05, 0.25, 0.5, 0.75, 0.95, 0.99])],
                   null_c_minmax=[float(cn.min()), float(cn.max())],
                   obs_rank_in_null=rank, draws=a.draws, secs=time.time() - t0,
                   top5_mean=[float(x) for x in np.array(nd["top5"]).mean(axis=0)])
        allout[N] = out
        print("  null: c = %.3f +- %.3f  [1%%,99%%] = [%.3f, %.3f] minmax=[%.3f,%.3f]" %
              (out["null_c_mean"], out["null_c_std"], out["null_c_q"][0], out["null_c_q"][-1],
               out["null_c_minmax"][0], out["null_c_minmax"][1]), flush=True)
        print("  OBSERVED c = %.4f -> percentile within null = %.3f" % (rec["c_obs"], rank), flush=True)
        with open(os.path.join(OUT, "nullmodel.json"), "w") as f:
            json.dump({str(k): v for k, v in allout.items()}, f, indent=1)
    print("saved s3/out/nullmodel.json")
