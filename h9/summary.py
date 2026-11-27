
"""h9/summary.py -- consolidated numbers for h9/report.md."""
import sys, os, math, json
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"; sys.path.insert(0,ROOT)
import numpy as np
def load(N,dt=0.1,T=10.0):
    z=np.load(os.path.join(ROOT,"h9","data","kern_N%d_dt%g_T%g.npz"%(N,dt,T))); return {k:z[k] for k in z.files}
def basis(ts,alpha,beta):
    nt=len(ts); L=nt*(ts[1]-ts[0]); k=np.arange(nt)
    xi=np.where(k<=(nt-1)//2,2*np.pi*k/L,2*np.pi*(k-nt)/L)
    Ea=np.exp(alpha*xi); Eb=np.exp(beta*xi); ph=np.exp(1j*np.outer(xi,ts))
    nrm=np.sqrt((np.abs(ph)**2).sum(1)*(Ea**2+Eb**2))
    B=np.zeros((2*nt,nt),dtype=complex)
    B[:nt,:]=(ph*Ea[:,None]).T/nrm[None,:]; B[nt:,:]=(ph*Eb[:,None]).T/nrm[None,:]
    return B,xi
out={}
for N,dt,T in [(2986,0.1,10.0),(14002,0.1,10.0),(30030,0.1,10.0),(2986,0.05,20.0)]:
    d=load(N,dt,T); ts=d['ts']; nt=len(ts); alpha=float(d['alpha']); beta=float(d['beta']); den=d['den']
    X0=math.log(N/2.); logN=math.log(N); dxi=math.pi/T
    B,xi=basis(ts,alpha,beta)
    Ps={}
    for tag,sg,X in [("P",+1,d['P']),("D",+1,d["Dm"]),("K",+1,d["K"]),("T",+1,d['E'])]:
        Mp=sg*dt*X/den; Mp=0.5*(Mp+Mp.conj().T); Ps[tag]=B.conj().T@Mp@B
    M=dt*d['E']/den; ev=np.linalg.eigvalsh(0.5*(M+M.conj().T)); nrm=float(abs(ev[int(np.argmax(np.abs(ev)))]))
    off=lambda A: A-np.diag(np.diag(A))
    dg=lambda A: np.diag(A)
    low=np.abs(xi)<X0; idx=np.where(low)[0]
    a=dg(Ps['P']); b=dg(Ps['D']); t=dg(Ps['T']); kk=dg(Ps['K'])
    r=dict(N=N,dt=dt,T=T,nt=nt,norm=nrm,delta=float(d['delta']),X0=X0,logN=logN,dxi=dxi)
    r['diag_collapse_low_maxrel']=float((np.abs(a-b)/np.abs(a))[low].max())
    r['diag_collapse_all_maxrel']=float(np.median(np.abs(a-b)/np.abs(a)))
    r['maxdiagP_low']=float(np.abs(a[low]).max()); r['maxdiagT_low']=float(np.abs(t[low]).max())
    r['maxdiag_sup']=float(np.abs(t).max())
    r['PLL_minus_DLL_rel']=float(np.linalg.norm(Ps['P'][np.ix_(idx,idx)]-Ps['D'][np.ix_(idx,idx)],2)/np.linalg.norm(Ps['P'][np.ix_(idx,idx)],2))
    r['TLL_over_PLL']=float(np.linalg.norm(Ps['T'][np.ix_(idx,idx)],2)/np.linalg.norm(Ps['P'][np.ix_(idx,idx)],2))
    r['offPD_rel']=float(np.linalg.norm(off(Ps['P'])-off(Ps['D']),'fro')/np.linalg.norm(off(Ps['P']),'fro'))
    r['offPK_rel']=float(np.linalg.norm(off(Ps['P'])-off(Ps['K']),'fro')/np.linalg.norm(off(Ps['P']),'fro'))
    r['offT_over_offP']=float(np.linalg.norm(off(Ps['T']),'fro')/np.linalg.norm(off(Ps['P']),'fro'))
    A=np.abs(Ps['T'])**2; tot=A.sum()
    prof=np.array([ (np.trace(A).real if j==0 else A[np.arange(j,nt),np.arange(0,nt-j)].sum()*2)/tot for j in range(nt)])
    cum=np.cumsum(prof)
    r['offprof']=dict(m0=float(prof[0]),m1=float(prof[1]),cum50=int(np.searchsorted(cum,.5)),
                      cum90=int(np.searchsorted(cum,.9)),cum95=int(np.searchsorted(cum,.95)),
                      xi50=float(np.searchsorted(cum,.5)*dxi),xi90=float(np.searchsorted(cum,.9)*dxi),
                      xi95=float(np.searchsorted(cum,.95)*dxi),noff_gt_1e3=int((prof>1e-3).sum()),
                      top5=float(np.sort(prof)[::-1][:5].sum()))
    K=np.abs(np.arange(nt)[None,:]-np.arange(nt)[:,None])
    def b95(P):
        for m in [0,1,2,4,8,12,16,24,32,48,64,100,200,400]:
            if np.linalg.norm(P*(K<=m),2)>=0.95*np.linalg.norm(P,2): return m
        return None
    r['b95_T']=b95(Ps['T']); r['b95_D']=b95(Ps['D'])
    r['b95_T_xi']=float(r['b95_T']*dxi) if r['b95_T'] else None
    r['Fdiag_T']=float((np.abs(t)**2).sum()/tot)
    r['sv']=[float(x) for x in np.linalg.svd(Ps['T'],compute_uv=False)[:6]]
    r['ratio_norm_symbol']=float(nrm/max(r['maxdiag_sup'],1e-30))
    r['ratio_comp_symbol']=float(np.linalg.norm(Ps['T'][np.ix_(np.where(~low)[0],np.where(~low)[0])],2)/max(r['maxdiag_sup'],1e-30))
    r['symbol_over_delta']=float(r['maxdiag_sup']/float(d['delta']))
    out["N%d_dt%g_T%g"%(N,dt,T)]=r
    print("\n== N=%d dt=%g T=%g : ||T||=%.6f delta=%.6f  X0=%.4f logN=%.4f dxi=%.4f"%(N,dt,T,nrm,float(d['delta']),X0,logN,dxi))
    print("  [diag collapse] median rel |sigP-sigD|/|sigP| = %.3f ; max over low band = %.3f"%(r['diag_collapse_all_maxrel'],r['diag_collapse_low_maxrel']))
    print("     max|sigP|(low)=%.4f  max|sigT|(low)=%.5f   ||P_LL-D_LL||/||P_LL||=%.2e  ||T_LL||/||P_LL||=%.2e"%(
        r['maxdiagP_low'],r['maxdiagT_low'],r['PLL_minus_DLL_rel'],r['TLL_over_PLL']))
    print("  [off-diagonal] ||off(P)-off(D)||/||off(P)||=%.3f  ||off(P)-off(K)||=%.3f  ||off(T)||/||off(P)||=%.3e"%(
        r['offPD_rel'],r['offPK_rel'],r['offT_over_offP']))
    print("  [T symbol vs norm] sup|sigT|=%.5f  ||T||/sup=%.2f  high-band comp/sup=%.2f  sup/delta=%.4f  ||T||/delta=%.3f"%(
        r['maxdiag_sup'],r['ratio_norm_symbol'],r['ratio_comp_symbol'],r['symbol_over_delta'],nrm/float(d['delta'])))
    print("  [banded] 95%% of ||T|| needs |dk|<=%s (dxi=%.3f -> dxi_band=%.2f); Toeplitz control D needs %s (dxi=%.2f)"%(
        r['b95_T'],dxi,r['b95_T_xi'],r['b95_D'],r['b95_D']*dxi))
    print("  [offset profile] m0=%.4f m1=%.4f; 50%% at j=%d (dxi=%.2f); 90%% j=%d (%.2f); 95%% j=%d (%.2f); #offsets>1e-3=%d"%(
        r['offprof']['m0'],r['offprof']['m1'],r['offprof']['cum50'],r['offprof']['xi50'],
        r['offprof']['cum90'],r['offprof']['xi90'],r['offprof']['cum95'],r['offprof']['xi95'],r['offprof']['noff_gt_1e3']))
json.dump(out,open(os.path.join(ROOT,"h9","data","summary.json"),"w"),indent=1,default=float)
print("\nsaved h9/data/summary.json")
