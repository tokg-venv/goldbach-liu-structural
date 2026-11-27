"""atk/d/probe_scaling.py -- N-scaling of the diagonal kernel value and of the point-eval bound."""
import sys, os, math, json
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, "audit", "a"))
import ll_core as lc
from g_imprim import g_imprim_grid

def Pdiag(sigma, t, p, CHI):
    s = complex(sigma, t)
    g = g_imprim_grid(np.array([s]), p=p, CHI=CHI)
    return (2.0/(p-1))*float(np.sum(np.abs(g)**2))

def kappa_sq(sigma, alpha, beta=0.125):
    D = beta - alpha
    return (1.0/(4*D))/math.sin(math.pi*(sigma-alpha)/D)

def run(p):
    N = 2*p; SN = lc.S_ser(N); CHI,_ = lc.char_table(p); lN = math.log(N)
    row = dict(N=N, p=p, logN=lN, phi=p-1)
    for sigma in [0.05, 0.08, 1/9, 0.11]:
        for t in [0.0, 2.5]:
            P = Pdiag(sigma, t, p, CHI)
            D = lc.D_N(2*sigma, N).real
            K = lc.K_N_fact(complex(sigma,t), complex(sigma,-t), SN, N)
            E = P - D - K
            # admissible alpha: use 0.01 (fixed), and paper alpha_N=1/logN if admissible
            b = {}
            for al in [0.01, 1.0/lN]:
                if al < sigma < 0.125:
                    b[str(round(al,4))] = abs(E)/((1+sigma)**2*kappa_sq(sigma, al))
            row[f"s{sigma:.4f}_t{t}"] = dict(P=P, D=D, K=K.real, E=E.real, absE=abs(E), bound=b)
    return row

if __name__ == "__main__":
    rows = []
    for p in [97, 199, 397, 797]:
        try:
            r = run(p); rows.append(r)
            print(f"N={r['N']:5d} logN={r['logN']:.3f}: ", end="")
            for key in ["s0.0500_t0.0","s0.0500_t2.5","s0.1111_t0.0","s0.1111_t2.5"]:
                d = r[key]
                print(f"[{key}: P={d['P']:7.3f} E={d['E']:+8.3f} b={d['bound']}] ", end="")
            print()
        except Exception as ex:
            print("N=", 2*p, "failed:", repr(ex))
    with open(os.path.join(ROOT,"atk","d","probe_scaling.json"),"w") as f: json.dump(rows,f,indent=1)
    print("saved")
