
import sys, os, time, json
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import numpy as np
import ll_core as lc
import toperator as to

def run(alpha, T, dt, N=194, beta=0.125):
    t0=time.time()
    op = to.Op(N=N, alpha=alpha, beta=beta, T=T, dt=dt)
    tb=time.time()-t0
    t0=time.time(); A = op.A_matrix(); ta=time.time()-t0
    t0=time.time(); Dm = op.dense(A); td=time.time()-t0
    t0=time.time()
    ev = np.linalg.eigvalsh(Dm)
    te=time.time()-t0
    M=op.M; n=op.Mtot
    G = A.conj() @ A.T
    normP = op.dt*(2.0/(op.p-1))*float(np.linalg.eigvalsh(G)[-1])
    res = dict(alpha=alpha,T=T,dt=dt,N=N,M=M,n=n,
               norm=float(max(abs(ev[0]),abs(ev[-1]))), normP=normP,
               evmin=float(ev[0]), evmax=float(ev[-1]),
               topabs=[float(x) for x in np.sort(np.abs(ev))[::-1][:6]],
               t_build=round(tb,1), t_A=round(ta,1), t_dense=round(td,1), t_eig=round(te,1))
    print(f"a={alpha} T={T} dt={dt} M={M} n={n}: ||T||={res['norm']:.6f} "
          f"||P||={normP:.4f} emax={res['evmax']:.4f} emin={res['evmin']:.4f} "
          f"top|eig|={['%.3f'%x for x in res['topabs']]} "
          f"[build {tb:.1f}s A {ta:.1f}s dense {td:.1f}s eig {te:.1f}s]", flush=True)
    return res

if __name__ == "__main__":
    out=[]
    for T,dt in [(2.5,0.05),(5.0,0.05),(10.0,0.05),(20.0,0.05),(5.0,0.025),(10.0,0.025),(20.0,0.025)]:
        out.append(run(0.10, T, dt))
    json.dump(out, open(os.path.join(ROOT,'routeb','scan_alpha010.json'),'w'), indent=1)
    print("DONE")
