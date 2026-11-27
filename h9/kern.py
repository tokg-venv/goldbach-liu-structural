
"""h9/kern.py -- extract the discrete operator kernel E_N(s,bar z)/((1+s)(1+bar z)) on the t-grid.

Reuses the validated chi-code path (sprint/C/scan2p.py) exactly as h2/c/core.py.
Saves: h9/data/kern_N{N}_dt{dt}_T{T}.npz  with ts, alpha, beta, P, Dm, K, E, den.
"""
import sys, os, math, json, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT,"sprint","C"), os.path.join(ROOT,"s","c")]:
    sys.path.insert(0, d)
import numpy as np
from scipy.special import gamma as GAM
import ll_core as LC
import scan2p as SC

def build(N, dt=0.1, T=10.0, beta=SC.BETA):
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
    Mh = 0.5*(M + M.conj().T)
    ev = np.linalg.eigvalsh(Mh)
    ia = int(np.argmax(np.abs(ev))); norm = float(abs(ev[ia]))
    delta = math.sqrt(SN/N)*math.log(N)**1.5
    return dict(N=N, dt=dt, T=T, alpha=alpha, beta=beta, ts=ts, s=s,
                P=P, Dm=Dm, K=K, E=E, den=den, norm=norm, delta=delta, SN=SN,
                herm=float(np.abs(M-M.conj().T).max()/np.abs(M).max()), secs=time.time()-t0)

if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--Ns", default="2986")
    ap.add_argument("--dt", type=float, default=0.1)
    ap.add_argument("--T", type=float, default=10.0)
    ap.add_argument("--outdir", default=os.path.join(ROOT,"h9","data"))
    a = ap.parse_args()
    os.makedirs(a.outdir, exist_ok=True)
    for N in [int(x) for x in a.Ns.split(",") if x.strip()]:
        d = build(N, dt=a.dt, T=a.T)
        fn = os.path.join(a.outdir, "kern_N%d_dt%g_T%g.npz" % (N, a.dt, a.T))
        np.savez_compressed(fn, ts=d["ts"], s=d["s"], P=d["P"], Dm=d["Dm"], K=d["K"],
                            E=d["E"], den=d["den"], alpha=d["alpha"], beta=d["beta"],
                            norm=d["norm"], delta=d["delta"], SN=d["SN"])
        print("N=%d norm=%.6f delta=%.6f c=%.4f herm=%.1e t=%.1fs -> %s" % (
            N, d["norm"], d["delta"], d["norm"]/d["delta"], d["herm"], d["secs"], fn), flush=True)
