"""Locate the peak of the K-quadratic-form response in t-frequency, for several N,
and compare with the admissible band edge log(N/2) and log N."""
import sys, os, math
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib_k as K
import explore1 as E

def scan(N, alpha=0.06, beta=0.125, w=2.5, xis=None, T=10.0, dt=0.02):
    ts = np.arange(-T, T+dt/2, dt)
    sigs = (alpha, beta)
    M = len(ts)
    lags = np.arange(-(M-1), M)*dt
    keys = {round(2*alpha,12): 2*alpha, round(alpha+beta,12): alpha+beta, round(2*beta,12): 2*beta}
    syms = {keys[r]: K.ksymbol(r, lags, N) for r in keys}
    rows = []
    for xi in xis:
        hs = [np.exp(sig*xi)*np.exp(1j*xi*ts)*np.exp(-(ts/w)**2) for sig in sigs]
        nrm2 = dt*sum(np.sum(np.abs(h)**2) for h in hs)
        Q = E.quadK_lines(hs, sigs, ts, syms, keys)
        rows.append((xi, Q.real/nrm2))
    return rows

if __name__ == "__main__":
    for N in (194, 262, 382):
        Lb = math.log(N/2.0)
        xis = np.array([-0.5*i for i in range(1, 15)])   # -0.5 .. -7.0
        rows = scan(N, xis=xis)
        best = min(rows, key=lambda r: r[1])
        print(f"N={N}: admissible edge log(N/2)={Lb:.3f}, log N={math.log(N):.3f}, log(pi/N)={math.log(math.pi/N):.3f}")
        print("   " + "  ".join(f"{x:+.1f}:{v:+.3e}" for x, v in rows))
        print(f"   -> best in scan: xi={best[0]:+.2f}  lambda={best[1]:+.4e}", flush=True)
