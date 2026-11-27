"""atk/d/probe_A4.py -- locate L-zero ordinates (poles of g_chi in the s-variable) for the 48 odd
chi mod 194, then test the paper's OWN lower-bound mechanism (Appendix A.4, Prop A.4):

   ||T_N|| >= 4 sigma |E_N(s, sbar)| / |1+s|^2 ,   s = sigma + i gamma,  sigma = 2 alpha   (paper)
   exact-kernel refinement:  ||T_N|| >= |E_N(s,sbar)| / ((1+sigma)^2 ||k_s||^2)

with E_N(s,sbar) = C_{N,gamma}/sigma^2 + O(1/sigma),  C_{N,gamma} = (2/phi) sum_chi m_chi(rho)^2.
Compare with the true discrete ||T_N|| (T=10: 3.4731 ; T=20: 3.617).
"""
import sys, os, math, json
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,"audit","a"))
import ll_core as lc
from g_imprim import g_imprim_grid

p = 97; N = 194; phi = 96
CHI,_ = lc.char_table(p)
# ---- locate zero ordinates: |g_chi(i t)| peaks
ts = np.arange(0.02, 15.0, 0.01)
G = g_imprim_grid(1j*ts, p=p, CHI=CHI)      # (48, len(ts))
absG = np.abs(G)
print("max |g| over grid:", absG.max())
# find local maxima above threshold
cand = []
for j in range(len(ts)):
    col = absG[:, j]
    for i in range(48):
        if col[i] > 8.0:
            if (i==0 or True):
                cand.append((absG[i,j], i, ts[j]))
cand.sort(reverse=True)
# cluster
zeros = []
for val, i, t in cand:
    if all(abs(t - z) > 0.05 for z in zeros):
        zeros.append(float(t))
    if len(zeros) >= 8: break
print("first zero ordinates gamma (from |L'/L| peaks):", [round(z,2) for z in zeros])

SN = lc.S_ser(N)
def bound_at(gamma, alpha):
    sigma = 2*alpha
    s = complex(sigma, gamma)
    P = (2.0/phi)*float(np.sum(np.abs(g_imprim_grid(np.array([s]), p=p, CHI=CHI))**2))
    D = lc.D_N(2*sigma, N).real
    K = lc.K_N_fact(s, s.conjugate(), SN, N)
    E = P - D - K
    b_paper = 4*sigma*abs(E)/abs(1+s)**2
    Delta = 0.125 - alpha
    ks = (1.0/(4*Delta))/math.sin(math.pi*(sigma-alpha)/Delta)
    b_exact = abs(E)/(abs(1+s)**2*ks)
    Cemp = sigma*sigma*(P - D - K)   # should approach C_{N,gamma} as sigma->0
    return dict(gamma=gamma, alpha=alpha, sigma=sigma, P=P, D=D, K=K.real, E=E.real,
                C_pole_expected=2.0/phi, C_emp=float(np.real(Cemp)),
                b_paper=float(b_paper), b_exact=float(b_exact), ks=float(ks))

print()
print("== paper Prop A.4 mechanism (sigma = 2 alpha) ==")
rows=[]
for gamma in zeros[:5]:
    for alpha in [0.03, 0.06]:
        try:
            r = bound_at(gamma, alpha); rows.append(r)
            print(f"gamma={gamma:5.2f} alpha={alpha:.2f} (sigma={2*alpha:.2f}): P={r['P']:.4f} D={r['D']:.4f} K={r['K']:.4f} E={r['E']:+.4f}"
                  f"  C_emp={r['C_emp']:.4f} (expect {r['C_pole_expected']:.4f}) | A.4 bound(paper)={r['b_paper']:.4f}  exact-kernel={r['b_exact']:.4f}")
        except Exception as ex:
            print("gamma",gamma,"alpha",alpha,"failed",repr(ex))
print()
print("true discrete ||T_N|| (rig/s3, alpha=0.06): 3.4731 (T=10), 3.617 (audit, T=20)")
json.dump(rows, open(os.path.join(ROOT,"atk","d","probe_A4.json"),"w"), indent=1)
