# audit/a/robust.py -- robustness of the NEW (paper-convention) ||T_N||
import sys, os, time, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE); sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import g_imprim as gi
import ll_core as lc
import toperator as to

N = 194; p = 97; PHI = 96
CHI, js = lc.char_table(p)

def A_euler(s):
    return gi.e_chi_grid(s, CHI)/(1.0+s)[None, :]

def run(alpha, T, dt, niter=250, dense_limit=1200):
    t0 = time.time()
    op = to.Op(N=N, alpha=alpha, beta=0.125, T=T, dt=dt)
    tb = time.time()-t0
    s = op.s_grid()
    Aold = op.A_matrix()
    Anew = Aold + A_euler(s)
    n = op.Mtot
    out = {}
    if n <= dense_limit:
        op.A = Aold; evo = np.linalg.eigvalsh(op.dense(Aold))
        op.A = Anew; evn = np.linalg.eigvalsh(op.dense(Anew))
        meth = 'dense'
    else:
        op.A = Aold; o, evo, _ = to.lanczos_extreme(op, niter=niter)
        op.A = Anew; o2, evn, _ = to.lanczos_extreme(op, niter=niter)
        meth = 'lanczos%d' % niter
    old = float(np.max(np.abs(evo))); new = float(np.max(np.abs(evn)))
    print(f"a={alpha:4.2f} T={T:5.1f} dt={dt:5.3f} M={op.M:5d} n={n:5d} [{meth}]: "
          f"||T||old={old:.6f}  ||T||new={new:.6f}  (build {tb:.1f}s)", flush=True)
    return dict(alpha=alpha, T=T, dt=dt, M=op.M, n=n, niter=(None if meth=='dense' else niter),
                normT_old=old, normT_new=new, meth=meth)

res = []
# (1) dense cross-check vs route-b dt test at alpha=0.10, T=10 (route-b: 2.237902 @ dt=0.10)
res.append(run(0.10, 10.0, 0.10))
# (2) same point, fine grid: route-b: 2.237824 @ dt=0.05
res.append(run(0.10, 10.0, 0.05))
# (3) dt sensitivity of new value at alpha=0.06 (main uses dt=0.03 -> 3.61705)
res.append(run(0.06, 20.0, 0.04))
# (4) T sensitivity at alpha=0.10 (main uses T=20 -> 2.14112)
res.append(run(0.10, 40.0, 0.05))
# (5) Lanczos niter sensitivity at alpha=0.04 (main uses 250 -> 5.44674)
res.append(run(0.04, 20.0, 0.02, niter=400))
json.dump(res, open(os.path.join(HERE,'robust.json'),'w'), indent=1)
print("ROBUST DONE")
