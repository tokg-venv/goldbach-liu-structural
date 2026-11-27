# audit/a/normT_compare.py -- ||T_N|| under old (primitive) vs paper (imprimitive) g_chi
# Reuses routeb/toperator.py + routeb/num_core.py unchanged (read-only); only the P-part
# matrix A[chi,i] = g_chi(s_i)/(1+s_i) is replaced by the paper-convention g_chi.
import sys, os, time, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE); sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, 'routeb'))
import g_imprim as gi
import ll_core as lc
import toperator as to

N = 194; p = 97; PHI = 96; T = 20.0; beta = 0.125
CHI, js = lc.char_table(p)

def A_euler_part(s):
    """A_e[chi,i] = e_chi(1/2+s_i)/(1+s_i)."""
    return gi.e_chi_grid(s, CHI)/(1.0 + s)[None, :]

def normP_of(A, dt):
    G = A.conj() @ A.T
    return dt*(2.0/PHI)*float(np.linalg.eigvalsh(G)[-1])

def deltaP_norm(Aold, Ae, dt):
    """Exact discrete operator norm of dP = P_new - P_old (rank <= 3*nch)."""
    n = Aold.shape[1]
    W = np.vstack([Aold, Ae, Ae])                 # (3*nch, n)
    Z = np.vstack([np.conj(Ae), np.conj(Aold), np.conj(Ae)])
    X = W @ Z.T                                   # (3*nch, 3*nch) = <W_k, conj(Z_l)>
    c = dt*(2.0/PHI)
    return c*float(np.linalg.svd(X, compute_uv=False)[0])

res = []
print("alpha   dt    M     n  | ||P||old ||P||new | ||T||old ||T||new | dP bound | meth", flush=True)
for alpha in (0.10, 0.08, 0.06, 0.04):
    dt = alpha/2.0
    t0 = time.time()
    op = to.Op(N=N, alpha=alpha, beta=beta, T=T, dt=dt)
    tbuild = time.time()-t0
    s = op.s_grid()
    t0 = time.time(); Aold = op.A_matrix(); tA = time.time()-t0
    Ae = A_euler_part(s)
    Anew = Aold + Ae
    nP_old = normP_of(Aold, dt); nP_new = normP_of(Anew, dt)
    dPb = deltaP_norm(Aold, Ae, dt)
    n = op.Mtot
    meth = 'dense' if n <= 1200 else 'lanczos'
    t0 = time.time()
    if n <= 1200:
        op.A = Aold; Dm = op.dense(Aold); ev_old = np.linalg.eigvalsh(Dm)
        old = float(np.max(np.abs(ev_old)))
        op.A = Anew; Dm2 = op.dense(Anew); ev_new = np.linalg.eigvalsh(Dm2)
        new = float(np.max(np.abs(ev_new)))
    else:
        op.A = Aold; old, evo, nb1 = to.lanczos_extreme(op, niter=250)
        op.A = Anew; new, evn, nb2 = to.lanczos_extreme(op, niter=250)
        ev_old = evo; ev_new = evn
    tel = time.time()-t0
    r = dict(alpha=alpha, dt=dt, M=op.M, n=n, normP_old=nP_old, normP_new=nP_new,
             normT_old=old, normT_new=new, deltaP_bound=dPb, meth=meth, t_build=tbuild, t_A=tA,
             t_eig=tel, top_old=[float(x) for x in np.sort(np.abs(ev_old))[::-1][:5]],
             top_new=[float(x) for x in np.sort(np.abs(ev_new))[::-1][:5]])
    res.append(r)
    print(f"{alpha:5.2f} {dt:6.3f} {op.M:5d} {n:5d} | {nP_old:7.4f} {nP_new:7.4f} | "
          f"{old:8.5f} {new:8.5f} | {dPb:8.4f} | {meth} (build {tbuild:.1f}s A {tA:.1f}s eig {tel:.1f}s)",
          flush=True)
    json.dump(res, open(os.path.join(HERE, 'normT_compare.json'), 'w'), indent=1)
print("NORM T DONE")
