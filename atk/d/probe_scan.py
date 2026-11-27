"""atk/d/probe_scan.py -- scan the point-evaluation reversal bound
   ||T_N|| >= |E_N(s, sbar)| / ((1+sigma)^2 * ||k_s||^2),  s = sigma + i t
over sigma,t, and across N.  Uses paper-convention (imprimitive) g_chi.
"""
import sys, os, math, json
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "audit", "a"))
import ll_core as lc
from g_imprim import g_imprim_grid

def kappa_sq(sigma, alpha, beta=0.125):
    D = beta - alpha
    return (1.0/(4*D))/math.sin(math.pi*(sigma-alpha)/D)

def E_diag(sigma, t, p, N, SN):
    s = complex(sigma, t)
    CHI, js = lc.char_table(p)
    g = g_imprim_grid(np.array([s]), p=p, CHI=CHI)      # (nch,1)
    Pdiag = (2.0/(p-1))*float(np.sum(np.abs(g)**2))     # 2/phi(N), phi(N)=p-1 for N=2p
    D = lc.D_N(2*sigma, N).real
    K = lc.K_N_fact(s, s.conjugate(), SN, N)
    return Pdiag, D, K, Pdiag - D - K

if __name__ == "__main__":
    out = {}
    for p in [97, 199]:
        N = 2*p; SN = lc.S_ser(N); ph = p-1
        lN = math.log(N)
        res = []
        for sigma in np.arange(0.050, 0.1201, 0.005):
            for t in [0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0]:
                P, D, K, E = E_diag(float(sigma), t, p, N, SN)
                best = None
                for alpha in [0.02, 0.04, 0.06]:
                    if not (alpha < sigma < 0.125): continue
                    ks = kappa_sq(sigma, alpha)
                    b = abs(E)/((1+sigma)**2*ks)
                    if best is None or b > best[1]: best = (alpha, b)
                res.append(dict(sigma=float(sigma), t=float(t), P=P, D=D, K=K.real,
                                E=E.real, absE=abs(E), best_alpha=best[0], bound=best[1]))
        bestall = max(res, key=lambda r: r["bound"])
        res.sort(key=lambda r: -r["bound"])
        out[f"N{N}"] = dict(logN=lN, best=bestall, top=res[:8])
        print(f"=== N={N} (logN={lN:.3f}, phi={ph}) : best point-eval lower bound ===")
        for r in res[:8]:
            print(f"  sigma={r['sigma']:.3f} t={r['t']:.1f}  P={r['P']:+.3f} D={r['D']:+.3f} K={r['K']:+.3f} E={r['E']:+.3f}  ||T||>= {r['bound']:.3f} (alpha={r['best_alpha']})")
        print()
    with open(os.path.join(ROOT, "atk", "d", "probe_scan.json"), "w") as f:
        json.dump(out, f, indent=1)
    print("saved atk/d/probe_scan.json")
