
"""h9/analyze5.py -- structure diagnostics for the 3 target N + symbol-vs-delta comparison."""
import sys, os, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
import numpy as np

def load(N, dt=0.1, T=10.0):
    z=np.load(os.path.join(ROOT,"h9","data","kern_N%d_dt%g_T%g.npz"%(N,dt,T)))
    return {k:z[k] for k in z.files}
def basis(ts,alpha,beta):
    nt=len(ts); L=nt*(ts[1]-ts[0]); k=np.arange(nt)
    xi=np.where(k<=(nt-1)//2,2*np.pi*k/L,2*np.pi*(k-nt)/L)
    Ea=np.exp(alpha*xi); Eb=np.exp(beta*xi); ph=np.exp(1j*np.outer(xi,ts))
    nrm=np.sqrt((np.abs(ph)**2).sum(1)*(Ea**2+Eb**2))
    B=np.zeros((2*nt,nt),dtype=complex)
    B[:nt,:]=(ph*Ea[:,None]).T/nrm[None,:]; B[nt:,:]=(ph*Eb[:,None]).T/nrm[None,:]
    return B,xi
def bandcap(Psi,xi,lo,hi):
    idx=np.where((np.abs(xi)>=lo)&(np.abs(xi)<hi))[0]
    return (float(np.linalg.norm(Psi[np.ix_(idx,idx)],2)), float(np.abs(np.diag(Psi)[idx]).max()), len(idx))

if __name__=="__main__":
    import argparse
    ap=argparse.ArgumentParser(); ap.add_argument("--Ns",default="2986,14002,30030")
    ap.add_argument("--dt",type=float,default=0.1); ap.add_argument("--T",type=float,default=10.0)
    ap.add_argument("--out",default="h9/data/structure.json")
    a=ap.parse_args()
    allout={}
    hdr="N      X0     logN   ||T||    delN    c     max|diag|  ||Dpart||  sigma1  sigma2  sigma5  effrank  "
    hdr+="| T: banded95 | D: banded95 | comp(high) maxdiag_high  ratio"
    print(hdr)
    for N in [int(x) for x in a.Ns.split(",")]:
        d=load(N,a.dt,a.T); ts=d['ts']; nt=len(ts); dt=a.dt
        alpha=float(d['alpha']); beta=float(d['beta']); den=d['den']
        X0=math.log(N/2.); logN=math.log(N)
        B,xi=basis(ts,alpha,beta)
        M=dt*d['E']/den; Mh=0.5*(M+M.conj().T); Psi=B.conj().T@Mh@B
        ev=np.linalg.eigvalsh(Mh); nrm=float(abs(ev[int(np.argmax(np.abs(ev)))]))
        dg=np.diag(Psi).copy(); Dpart=B@np.diag(dg)@B.conj().T
        sv=np.linalg.svd(Psi,compute_uv=False)
        er=(sv.sum()**2)/(sv**2).sum()
        # banded thresholds for 95% of norm
        K=np.abs(np.arange(nt)[None,:]-np.arange(nt)[:,None])
        def b95(P):
            best=None
            for m in [0,1,2,4,8,12,16,24,32,48,64,100,200]:
                if np.linalg.norm(P*(K<=m),2) >= 0.95*np.linalg.norm(P,2): best=m; break
            return best
        bT=b95(Psi)
        MPC=B.conj().T@(dt*(-d['Dm'])/den)@B; bD=b95(MPC)
        ch,dh,nh=bandcap(Psi,xi,X0,1e9)
        rec=dict(N=N,X0=X0,logN=logN,norm=nrm,delta=float(d['delta']),c=nrm/float(d['delta']),
                 maxdiag=float(np.abs(dg).max()), Dpart_norm=float(np.linalg.norm(Dpart,2)),
                 sv=[float(x) for x in sv[:8]], effrank=float(er),
                 b95_T=bT, b95_D=bD, comp_high=ch, maxdiag_high=dh, nmodes_high=nh, ratio=ch/dh)
        # also ||T - Dpart|| and symbol-type bound with 2x2 block-diagonal compression
        allout[N]=rec
        print("%-6d %6.3f %6.3f  %.5f  %.5f %.3f  %9.5f  %8.4f  %.4f %.4f %.4f  %6.2f  |  %-4s %-4s  %.4f %.5f  %.2f"%(
            N,X0,logN,nrm,float(d['delta']),nrm/float(d['delta']),rec['maxdiag'],rec['Dpart_norm'],
            sv[0],sv[1],sv[4],er,str(bT),str(bD),ch,dh,rec['ratio']))
        red=float(np.linalg.norm(Psi-np.diag(dg),'fro')/np.linalg.norm(Psi,'fro'))
        print("        ||Psi - diag(Psi)||_F/||Psi||_F = %.4f   ||T-Dpart||_2/||T|| = %.3f   top sv profile %s"%(
            red, float(np.linalg.norm(Mh-Dpart,2))/nrm, np.round(sv[:5],3)))
    json.dump(allout,open(a.out,'w'),indent=1,default=float); print("saved",a.out)
