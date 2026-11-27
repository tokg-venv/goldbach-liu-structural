# audit/a/normP_compare.py -- ||P_N|| = (2/phi) lambda_max(Gram) under both conventions
import sys, os, time, json
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
import g_imprim as gi
import ll_core as lc

p = 97; N = 194; PHI = 96          # phi(194)=96, |X_N^-| = 48
T = 20.0; beta = 0.125
CHI, js = lc.char_table(p)

def build(alpha, dt):
    M = int(round(2*T/dt)) + 1
    t = -T + dt*np.arange(M)
    s = np.concatenate([alpha + 1j*t, beta + 1j*t])
    return s

def normP(A, dt):
    G = A.conj() @ A.T
    ev = np.linalg.eigvalsh(G)
    return dt*(2.0/PHI)*float(ev[-1]), ev

def A_old_grid(s):
    n = len(s); A = np.empty((CHI.shape[0], n), np.complex128)
    for i, si in enumerate(s):
        A[:, i] = lc.g_chi(si, p, CHI)/(1.0+si)
    return A

def A_new_grid(s):
    n = len(s); A = np.empty((CHI.shape[0], n), np.complex128)
    t0 = time.time()
    Gp = gi.g_prim_grid(s, p, CHI)          # (48,n)
    Ge = gi.e_chi_grid(s, CHI)              # (48,n)
    A = (Gp + Ge)/(1.0 + s)[None, :]
    return A, Gp, Ge

out = []
print("alpha      dt     M   |  ||P||_old (routeb) | ||P||_new (paper) | ratio  | time", flush=True)
for alpha in (0.10, 0.08, 0.06, 0.04):
    dt = alpha/2.0
    s = build(alpha, dt)
    t0 = time.time()
    Aold = A_old_grid(s)
    nP_old, ev_old = normP(Aold, dt)
    Anew, Gp, Ge = A_new_grid(s)
    nP_new, ev_new = normP(Anew, dt)
    # diagnostics: relative size of Euler part, top eigenvector overlap
    nrmA_old = float(np.linalg.norm(Aold)); nrmE = float(np.linalg.norm(Ge/(1.0+s)[None, :]))
    G_old = Aold.conj() @ Aold.T
    w_old, V_old = np.linalg.eigh(G_old)
    v1 = V_old[:, -1]
    A_prim_only = Gp/(1.0+s)[None, :]
    nP_primvec, _ = normP(A_prim_only, dt)
    out.append(dict(alpha=alpha, dt=dt, M=len(s)//2, normP_old=nP_old, normP_new=nP_new,
                    normP_new_viaGp=nP_primvec, rat_GE=nrmE/nrmA_old,
                    top_ev_old=[float(x) for x in ev_old[::-1][:5]],
                    top_ev_new=[float(x) for x in ev_new[::-1][:5]]))
    print(f"{alpha:5.2f} {dt:8.4f} {len(s)//2:5d} | {nP_old:19.5f} | {nP_new:19.5f} | "
          f"{nP_new/nP_old:6.4f} | {time.time()-t0:5.1f}s", flush=True)
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'normP_compare.json'),'w'), indent=1)
print("NORM P DONE")
