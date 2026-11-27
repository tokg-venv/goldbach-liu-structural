"""h2/c/core.py -- c̄(N)=||T_N||/delta_N measurement with component diagnostics.

Reuses sprint/C/scan2p.py (validated 口径): paper g_chi via mod-N Hurwitz + group FFT,
D_N/K_N fastcore corrected (p=2 single subtraction). Adds: ||P||, ||D||, ||K||, ||D+K||,
tr(P), |g|^2 quantiles, factor structure of N.
"""
import sys, os, math, json, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT,"sprint","C"), os.path.join(ROOT,"s","c"), os.path.join(ROOT,"r","n")]:
    sys.path.insert(0, d)
import numpy as np
from scipy.special import gamma as GAM
import ll_core as LC
import scan2p as SC

def factor_powers(n):
    n = int(n); out = []; d = 2
    while d*d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0: n //= d; e += 1
            out.append((d,e))
        d += 1 if d == 2 else 2
    if n > 1: out.append((n,1))
    return out

def measure(N, dt=0.1, T=10.0, beta=SC.BETA):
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
    scale = np.abs(den).max()
    def opnorm(A):
        return float(np.linalg.norm(A, 2))
    nP = opnorm(P); nD = opnorm(Dm); nK = opnorm(K); nDK = opnorm(Dm+K)
    _den = (1.0+s)[:,None]*np.conj(1.0+s)[None,:]
    nPop = dt*opnorm(P/_den); nDop = dt*opnorm(Dm/_den); nKop = dt*opnorm(K/_den); nDKop = dt*opnorm((Dm+K)/_den)
    M = dt*E/den
    herm = float(np.abs(M - M.conj().T).max()/np.abs(M).max())
    M = 0.5*(M + M.conj().T)
    ev = np.linalg.eigvalsh(M)
    ia = int(np.argmax(np.abs(ev))); norm = float(abs(ev[ia]))
    evs = np.sort(np.abs(ev))[::-1][:6]
    delta = math.sqrt(SN/N) * math.log(N)**1.5
    ag = np.abs(g)**2
    qs = np.quantile(ag, [0.5,0.9,0.99,0.999])
    fp = factor_powers(N)
    om = len(fp); bigO = int(sum(e for q,e in fp))
    sqfree = all(e == 1 for q,e in fp)
    maxp = int(fp[-1][0])
    rec = dict(N=int(N), dt=dt, T=T, alpha=alpha, beta=beta, S=SN, delta=delta,
               norm=norm, c=norm/delta, nch=int(phiN/2), phi2=phiN/2.0,
               nP=nP, nD=nD, nK=nK, nDK=nDK, nPop=nPop, nDop=nDop, nKop=nKop, nDKop=nDKop, trP=float(np.trace(P).real),
               ev1=float(evs[0]), ev2=float(evs[1]), ev3=float(evs[2]),
               evtop_sign=float(np.sign(ev[ia])), herm=herm,
               g2mean=float(ag.mean()), g2max=float(ag.max()),
               g2q50=float(qs[0]), g2q90=float(qs[1]), g2q99=float(qs[2]), g2q999=float(qs[3]),
               omega=om, bigOmega=bigO, sqfree=int(sqfree), maxp=maxp,
               fac=[[int(q),int(e)] for q,e in fp],
               secs=time.time()-t0)
    return rec

if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--Ns", required=True)
    ap.add_argument("--dt", type=float, default=0.1)
    a = ap.parse_args()
    Ns = [int(x) for x in a.Ns.split(",") if x.strip()]
    with open(a.out, "a") as f:
        for N in Ns:
            try:
                rec = measure(N, dt=a.dt)
                f.write(json.dumps(rec)+chr(10)); f.flush()
                print("N=%d c=%.5f nP=%.3f nDK=%.3f nT=%.4f om=%d t=%.1fs" % (N, rec["c"], rec["nP"], rec["nDK"], rec["norm"], rec["omega"], rec["secs"]), flush=True)
            except Exception as e:
                print("N=%d FAIL %r" % (N, e), flush=True)
