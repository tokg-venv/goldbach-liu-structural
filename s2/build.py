
"""s2/build.py -- build discrete operator M = dt*E_N/den (validated pipeline) and save FULL spectrum.

Reuses the exact validated chi-code path (sprint/C/scan2p.py) as h2/c/core.py and h9/kern.py.
Saves: s2/data/spec_N{N}_dt{dt}_T{T}.npz with signed eigenvalues, singular values, meta.
"""
import sys, os, math, json, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT,"sprint","C")]:
    sys.path.insert(0, d)
import numpy as np
from scipy.special import gamma as GAM
import ll_core as LC
import scan2p as SC

def build(N, dt=0.1, T=10.0, beta=SC.BETA, outdir=None):
    t0 = time.time()
    alpha = 1.0/math.log(N)
    ts = np.arange(-T, T + 1e-9, dt); nt = len(ts)
    s = np.concatenate([alpha + 1j*ts, beta + 1j*ts]); n = len(s)
    SN = LC.S_ser(N)
    ci = SC.char_data(N)
    g, phiN = SC.g_matrix(N, s, charinfo=ci)
    P = (2.0/phiN) * (g @ g.conj().T)
    W = s[:,None] + s.conj()[None,:]
    uw, inv = np.unique(np.round(W.real,9) + 1j*np.round(W.imag,9), return_inverse=True)
    idx = inv.reshape(W.shape)
    Dv, PNv, Zv = SC.pieces_fast(uw, N)
    baseW = (N ** (-uw)) * SN * Zv * PNv
    G1 = baseW * GAM(uw); G2 = baseW / GAM(1.0 - uw)
    Dm = Dv[idx]; g1 = G1[idx]; g2 = G2[idx]
    A1 = GAM(0.5 - s); B1 = 1.0/GAM(0.5 + s)
    C1 = np.conj(B1); D1 = np.conj(A1)
    K = g1*(A1[:,None]*C1[None,:] + B1[:,None]*D1[None,:]) - g2*(A1[:,None]*D1[None,:])
    E = P - Dm - K
    den = (1.0+s)[:,None]*np.conj(1.0+s)[None,:]
    M = dt*E/den
    herm = float(np.abs(M-M.conj().T).max()/np.abs(M).max())
    Mh = 0.5*(M+M.conj().T)
    ev = np.linalg.eigvalsh(Mh)             # ascending
    sig = np.sort(np.abs(ev))[::-1]         # singular values descending (NOTE: must sort |ev|)
    norm = float(sig[0])
    delta = math.sqrt(SN/N)*math.log(N)**1.5
    rec = dict(N=int(N), dt=dt, T=T, alpha=alpha, beta=beta, SN=SN, delta=float(delta),
               norm=norm, c=norm/float(delta), herm=herm, n=n, nt=nt,
               seconds=time.time()-t0)
    if outdir:
        os.makedirs(outdir, exist_ok=True)
        fn = os.path.join(outdir, "spec_N%d_dt%g_T%g.npz" % (N, dt, T))
        np.savez_compressed(fn, sig=sig, ev=ev, meta=json.dumps(rec))
    return rec, sig, ev

if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--Ns", required=True)
    ap.add_argument("--dt", type=float, default=0.1)
    ap.add_argument("--T", type=float, default=10.0)
    ap.add_argument("--outdir", default=os.path.join(ROOT,"s2","data"))
    a = ap.parse_args()
    for N in [int(x) for x in a.Ns.split(",") if x.strip()]:
        rec, sig, ev = build(N, dt=a.dt, T=a.T, outdir=a.outdir)
        # quick diagnostics
        s2 = float((sig**2).sum()); r2 = s2/sig[0]**2
        pr = float(sig.sum()**2/s2)
        print("N=%d dt=%g T=%g  ||T||=%.6f delta=%.6f c=%.4f herm=%.1e n=%d  r2=%.4f PR=%.3f t=%.1fs" % (
            N, a.dt, a.T, rec["norm"], rec["delta"], rec["c"], rec["herm"], rec["n"], r2, pr, rec["seconds"]), flush=True)
