"""atk/d/probe_pointeval.py -- quick probe: can point-evaluation (Prop 5.4 / eq.(5.8)) reversed
give a rigorous LOWER bound for ||T_N||?

Inequality (Prop 5.4, Cauchy-Schwarz in H_N):
   |E_N(s,zbar)| <= ||T_N|| * |1+s||1+z| / sqrt(8 d_N(s) d_N(z))
Reversed, at z=s=sigma (real):
   ||T_N|| >= |E_N(sigma,sigma)| / ( (1+sigma)^2 * ||k_sigma||^2 ),
   ||k_sigma||^2 = (1/(4 Delta)) csc(pi(sigma-alpha)/Delta)      (exact reproducing kernel, eq (5.6))

Also measures the N-dependence of P_diag = (2/phi) sum_chi |g_chi(sigma)|^2  (the pointwise
character correlation diagonal, i.e. the diagonal kernel value of P_N).
"""
import sys, os, math
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import ll_core as lc
sys.path.insert(0, os.path.join(ROOT, "audit", "a"))
from g_imprim import g_imprim_grid, g_imprim_direct

def diag(N, sigma, p):
    CHI, js = lc.char_table(p)
    s = np.array([complex(sigma)])
    g = g_imprim_grid(s, p=p, CHI=CHI)          # (nch,1), paper convention (imprimitive)
    phi = p - 1
    Pdiag = (2.0/phi) * float(np.sum(np.abs(g)**2))
    SN = lc.S_ser(N)
    D = lc.D_N(2*sigma, N)
    K = lc.K_N_fact(sigma, sigma, SN, N)
    E = Pdiag - D - K
    return dict(N=N, p=p, sigma=sigma, Pdiag=Pdiag, D=D.real, D_im=D.imag,
                K=K, E=E, SN=SN, nch=len(js))

def kappasq(sigma, alpha, beta=0.125):
    Delta = beta - alpha
    t = (sigma - alpha)/Delta
    return (1.0/(4*Delta))/math.sin(math.pi*t)

if __name__ == "__main__":
    sigma_star = 1.0/9.0
    print("== diagonal kernel value E_N(sigma*,sigma*) and point-evaluation lower bound ==")
    for p in [97, 199, 397]:
        N = 2*p
        r = diag(N, sigma_star, p)
        print(f"N={N:5d} logN={math.log(N):5.2f}  Pdiag={r['Pdiag']:+.6e}  D={r['D']:+.6e} (im {r['D_im']:.1e})  K={r['K'].real:+.6e}  E={r['E'].real:+.6e}")
        for alpha in [0.06, 0.04, 0.02]:
            ks = kappasq(sigma_star, alpha)
            bound = abs(r['E'].real)/((1+sigma_star)**2 * ks)
            print(f"     alpha={alpha}: ||k||^2={ks:.4f}  point-eval lower bound ||T_N|| >= {bound:.4f}")
    print()
    print("== t-scan of the diagonal at N=194, sigma=1/9 ==")
    p, N = 97, 194
    CHI, js = lc.char_table(p)
    SN = lc.S_ser(N)
    ts = [0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 6.0, 8.0, 10.0, 12.0]
    for t in ts:
        s = complex(sigma_star, t)
        g = g_imprim_grid(np.array([s]), p=p, CHI=CHI)
        Pdiag = (2.0/48.0)*float(np.sum(np.abs(g)**2))
        D = lc.D_N(2*sigma_star, N)
        K = lc.K_N_fact(s, s.conjugate(), SN, N)
        E = Pdiag - D - K
        ks = kappasq(sigma_star, 0.06)
        bound = abs(E)/((1+sigma_star)**2 * ks)
        print(f"t={t:5.2f}  Pdiag={Pdiag:+.5e}  K={K.real:+.3e}  E={E.real:+.5e} (|E|={abs(E):.3e})  bound={bound:.4f}")
