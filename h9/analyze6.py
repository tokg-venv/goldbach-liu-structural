
"""h9/analyze6.py -- (i) literal band-edge window test (task's exact proposal),
(ii) T=20 robustness for the dense-structure conclusion."""
import sys, os, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
import numpy as np
def load(N,dt=0.1,T=10.0):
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
def winerr(Kt,ts,t0,W,tau):
    dt=ts[1]-ts[0]; nt=len(ts); m=int(round(tau/dt))
    I=np.where(np.abs(ts-t0)<=W/2)[0]
    Ii=[i for i in I if i+m<nt]
    if len(Ii)<4: return None
    A=Kt[np.ix_(Ii,Ii)]; Bm=Kt[np.ix_([i+m for i in Ii],[i+m for i in Ii])]
    dd=np.linalg.norm(A,'fro')
    # control: same matrix in a far-away window of same size
    J=[i for i in I if i+2*m<nt]
    if len(J)>=4:
        Ac=Kt[np.ix_(J,J)]; Bc=Kt[np.ix_([i+2*m for i in J],[i+2*m for i in J])]
        ctrl=np.linalg.norm(Bc-Ac,'fro')/max(np.linalg.norm(Ac,'fro'),1e-300)
    else: ctrl=float('nan')
    return float(np.linalg.norm(Bm-A,'fro')/dd), float(ctrl)

def report(N,dt=0.1,T=10.0,tag=""):
    d=load(N,dt,T); ts=d['ts']; nt=len(ts); alpha=float(d['alpha']); beta=float(d['beta']); den=d['den']
    X0=math.log(N/2.)
    B,xi=basis(ts,alpha,beta)
    M=dt*d['E']/den; Mh=0.5*(M+M.conj().T); Psi=B.conj().T@Mh@B
    ev=np.linalg.eigvalsh(M); nrm=float(abs(ev[int(np.argmax(np.abs(ev)))]))
    K=np.abs(np.arange(nt)[None,:]-np.arange(nt)[:,None])
    def b95(P):
        for m in [0,1,2,4,8,12,16,24,32,48,64,100,200,400]:
            if np.linalg.norm(P*(K<=m),2)>=0.95*np.linalg.norm(P,2): return m
        return None
    dg=np.diag(Psi)
    out=dict(N=N,T=T,nt=nt,norm=nrm,delta=float(d['delta']),maxdiag=float(np.abs(dg).max()),
             Fdiag=float((np.abs(dg)**2).sum()/(np.abs(Psi)**2).sum()), b95=b95(Psi),
             b95_D=b95(B.conj().T@(dt*(-d['Dm'])/den)@B),
             red=float(np.linalg.norm(Psi-np.diag(dg),'fro')/np.linalg.norm(Psi,'fro')))
    # band-edge restricted operator in position space, and its window translation test
    idx=np.where(np.abs(xi)>=X0)[0]
    Pbe=Psi[np.ix_(idx,idx)]
    Kbe=(B[:,idx]@Pbe@B[:,idx].conj().T)
    rows=[]
    for t0 in [-6.,-3.,0.,3.,6.]:
        for W in [4.,8.]:
            for tau in [0.2,0.5,1.0]:
                r=winerr(Kbe,ts,t0,W,tau)
                if r: rows.append((tau,r[0],r[1]))
    med=lambda tau,i: float(np.median([x[i] for x in rows if abs(x[0]-tau)<1e-9])) if any(abs(x[0]-tau)<1e-9 for x in rows) else None
    out['be_window']={"tau%g"%t:(med(t,1),med(t,2)) for t in [0.2,0.5,1.0]}
    out['be_norm']=float(np.linalg.norm(Pbe,2))
    return out

if __name__=="__main__":
    print("=== robustness: N=2986, T=10 vs T=20 ===")
    o10=report(2986,0.1,10.0); o20=report(2986,0.05,20.0)
    for o in [o10,o20]:
        print("  T=%-3g nt=%-3d ||T||=%.6f  max|diag|=%.5f  Fdiag=%.4f  banded95=%s (Toeplitz control %s)  ||Psi-diag||_F/||Psi||_F=%.4f"%(
            o['T'],o['nt'],o['norm'],o['maxdiag'],o['Fdiag'],o['b95'],o['b95_D'],o['red']))
        print("      band-edge (|xi|>X0) compression norm=%.4f ; window translation test (band-edge kernel): "%o['be_norm']+
              " ".join("%s: err=%.3f ctrl=%.3f"%(k,v[0],v[1]) for k,v in o['be_window'].items()))
    print("\n=== 3 target N: full operator vs band-edge-restricted, translation test ===")
    for N in [2986,14002,30030]:
        o=report(N); print("  N=%-6d ||T||=%.5f max|diag|=%.5f  bandedge-comp=%.4f  band-edge window test: "%(N,o['norm'],o['maxdiag'],o['be_norm'])+
              " ".join("%s:%.3f/%.3f"%(k,v[0],v[1]) for k,v in o['be_window'].items()))
