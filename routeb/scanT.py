
import sys, os, time, json
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import numpy as np
import toperator as to

def run(alpha, T, dt, N=194, niter=200, dense_limit=2500):
    t0=time.time()
    op = to.Op(N=N, alpha=alpha, beta=0.125, T=T, dt=dt)
    tbuild = time.time()-t0
    t0=time.time(); op.A = op.A_matrix(); tA = time.time()-t0
    M=op.M; n=op.Mtot
    if n <= dense_limit:
        t0=time.time(); Dm = op.dense(op.A); ev = np.linalg.eigvalsh(Dm); td=time.time()-t0
        nrm = float(max(abs(ev[0]),abs(ev[-1]))); nb = n; meth='dense'
    else:
        t0=time.time(); nrm, ev, nb = to.lanczos_extreme(op, niter=niter); td=time.time()-t0
        meth='lanczos'
    print(f"a={alpha} T={T:6.1f} dt={dt} M={M:5d} n={n:5d}: ||T||={nrm:.6f}  "
          f"[{meth} {td:.1f}s, iters={nb}] symbols {tbuild:.1f}s A {tA:.1f}s", flush=True)
    return dict(alpha=alpha,T=T,dt=dt,N=N,M=M,n=n,norm=nrm,meth=meth,iters=int(nb),
                top=[float(x) for x in np.sort(np.abs(ev))[::-1][:6]])

if __name__ == "__main__":
    out=[]
    for T in [40.0, 80.0, 160.0]:
        out.append(run(0.10, T, 0.05))
    out.append(run(0.10, 160.0, 0.025))
    json.dump(out, open(os.path.join(ROOT,'routeb','scanT_alpha010.json'),'w'), indent=1)
    print("DONE")
