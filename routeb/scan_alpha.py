
import sys, os, time, json
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import numpy as np
import toperator as to

def run(alpha, T, dt, N=194, niter=250, dense_limit=1200):
    t0=time.time()
    op = to.Op(N=N, alpha=alpha, beta=0.125, T=T, dt=dt)
    tbuild = time.time()-t0
    t0=time.time(); op.A = op.A_matrix(); tA = time.time()-t0
    M=op.M; n=op.Mtot
    G = op.A.conj() @ op.A.T
    normP = op.dt*(2.0/(op.p-1))*float(np.linalg.eigvalsh(G)[-1])
    t0=time.time()
    if n <= dense_limit:
        Dm = op.dense(op.A); ev = np.linalg.eigvalsh(Dm); nb=n; meth='dense'
    else:
        nrm, ev, nb = to.lanczos_extreme(op, niter=niter); meth='lanczos'
    tl = time.time()-t0
    nrm = float(np.max(np.abs(ev)))
    print(f"a={alpha:<5} T={T:5.1f} dt={dt:<6} N={N} M={M:5d} n={n:5d}: ||T||={nrm:.6f} "
          f"||P||={normP:7.4f} iters={nb} [{meth}] "
          f"top={['%.3f'%x for x in np.sort(np.abs(ev))[::-1][:5]]} "
          f"(sym {tbuild:.1f}s A {tA:.1f}s op {tl:.1f}s)", flush=True)
    return dict(alpha=alpha,T=T,dt=dt,N=N,M=M,n=n,norm=nrm,normP=normP,meth=meth,iters=int(nb),
                top=[float(x) for x in np.sort(np.abs(ev))[::-1][:8]])

if __name__ == "__main__":
    out=[]
    jobs = [
        (0.08, 20.0, 194), (0.06, 20.0, 194), (0.04, 20.0, 194),
        (0.08, 40.0, 194), (0.06, 40.0, 194), (0.04, 40.0, 194),
        (0.10, 20.0, 398), (0.06, 20.0, 398),
    ]
    for alpha,T,N in jobs:
        out.append(run(alpha, T, alpha/2.0, N=N))
        json.dump(out, open(os.path.join(ROOT,'routeb','scan_alpha_main.json'),'w'), indent=1)
    print("DONE")
