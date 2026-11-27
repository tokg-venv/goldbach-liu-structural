
"""h9/analyze7.py -- WHAT the structure is: diagonal collapse vs off-diagonal survival;
offset-mass profile (finite # of Toeplitz blocks?); symbol-vs-delta table."""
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
if __name__=="__main__":
    for N in [2986,14002,30030]:
        d=load(N); ts=d['ts']; nt=len(ts); dt=0.1
        alpha=float(d['alpha']); beta=float(d['beta']); den=d['den']; X0=math.log(N/2.); logN=math.log(N)
        B,xi=basis(ts,alpha,beta)
        Psi={}
        for tag,X in [("P",d['P']),("D",-d['Dm']),("K",-d['K']),("T",d['E'])]:
            Mp=dt*X/den; Mp=0.5*(Mp+Mp.conj().T); Psi[tag]=B.conj().T@Mp@B
        ev=np.linalg.eigvalsh(dt*d['E']/den); nrm=float(abs(ev[int(np.argmax(np.abs(ev)))]))
        print("\n===== N=%d  ||T||=%.6f  delta=%.6f  X0=%.4f logN=%.4f"%(N,nrm,float(d['delta']),X0,logN))
        # diagonal collapse
        low=np.abs(xi)<X0; high=~low
        for nm,mask in [("low |xi|<X0",low),("high",high)]:
            a=np.diag(Psi['P'])[mask]; b=np.diag(Psi['D'])[mask]
            rel=np.abs(a-b)/np.maximum(np.abs(a),1e-300)
            print("   diag collapse %-12s: max rel |sigP-sigD|/|sigP| = %.2e ; max|sigP|=%.4f  max|sigP-sigD|=%.2e"%(nm,rel.max(),np.abs(a).max(),np.abs(a-b).max()))
        # off-diagonal survival: ||offdiag(P-D)|| / ||offdiag(P)||
        def off(M): return M-np.diag(np.diag(M))
        for pr in [("P","D"),("P","K")]:
            A=off(Psi[pr[0]]); Bm=off(Psi[pr[1]])
            print("   off-diag: ||off(%s)-off(%s)||_F/||off(%s)||_F = %.3f   (diag-only: %.2e)"%(
                pr[0],pr[1],pr[0],np.linalg.norm(A-Bm,'fro')/np.linalg.norm(A,'fro'),
                np.abs(np.diag(Psi[pr[0]])-np.diag(Psi[pr[1]])).max()/np.abs(np.diag(Psi[pr[0]])).max()))
        # offset mass profile of Psi_T
        A=np.abs(Psi['T'])**2; tot=A.sum()
        prof=np.array([A[np.arange(max(0,-j)),np.arange(max(0,j))].sum() if False else 0.0 for j in range(0)])
        prof=[]
        for j in range(0,nt):
            if j==0: v=np.trace(A).real
            else: v=A[np.arange(j,nt),np.arange(0,nt-j)].sum()*2  # +-j
            prof.append(v/tot)
        prof=np.array(prof); cum=np.cumsum(prof)
        print("   offset mass profile m_j (|k'-k|=j, both signs): m0=%.4f m1=%.4f m2=%.4f; cum: 50%% at j=%d, 90%% at j=%d, 95%% at j=%d"%(
            prof[0],prof[1],prof[2],int(np.searchsorted(cum,0.5)),int(np.searchsorted(cum,0.9)),int(np.searchsorted(cum,0.95))))
        print("   dxi=%.4f -> 50%%%/90%%%/95%% coherence in xi: %.2f / %.2f / %.2f  (logN=%.2f)"%(
            xi[1]-xi[0], np.searchsorted(cum,0.5)*(xi[1]-xi[0]), np.searchsorted(cum,0.9)*(xi[1]-xi[0]),
            np.searchsorted(cum,0.95)*(xi[1]-xi[0]), logN))
        m5=np.sort(prof)[::-1][:5].sum()
        print("   top-5 offsets carry %.3f of mass; number of offsets with m_j>1e-3: %d"%(m5,int((prof>1e-3).sum())))
        # symbol vs delta_N table
        sd=float(np.abs(np.diag(Psi['T'])).max())
        print("   SYMBOL: sup|sigma|=%.5f  ||T||/sup|sigma|=%.2f  sup|sigma|/delta=%.4f   ||T||/delta=%.3f"%(
            sd,nrm/sd,sd/float(d['delta']),nrm/float(d['delta'])))
