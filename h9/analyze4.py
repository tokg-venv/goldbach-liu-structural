
"""h9/analyze4.py -- Gate (line-pair correct, leakage-calibrated).
Question: is T_N at the band edge approximately translation invariant (=> symbol)?
Controls: -D is EXACTLY a function of t_i-t_j (pure convolution in t) => its
frequency kernel measures the finite-window leakage floor of this discretisation.
"""
import sys, os, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
import numpy as np

def load(N, dt=0.1, T=10.0):
    z=np.load(os.path.join(ROOT,"h9","data","kern_N%d_dt%g_T%g.npz"%(N,dt,T)))
    return {k:z[k] for k in z.files}

def basis(ts, alpha, beta, taper=None):
    nt=len(ts); L=nt*(ts[1]-ts[0]); k=np.arange(nt)
    xi=np.where(k<=(nt-1)//2, 2*np.pi*k/L, 2*np.pi*(k-nt)/L)
    w = np.ones(nt) if taper is None else taper
    Ea=np.exp(alpha*xi); Eb=np.exp(beta*xi)
    ph=np.exp(1j*np.outer(xi,ts))*w[None,:]
    nrm=np.sqrt(((np.abs(ph)**2).sum(1))*(Ea**2+Eb**2)/1.0)  # per-column eucl. norm with both lines
    nrm=np.sqrt((np.abs(ph)**2).sum(1)*(Ea**2+Eb**2))
    B=np.zeros((2*nt,nt),dtype=complex)
    B[:nt,:]=(ph*Ea[:,None]).T/nrm[None,:]
    B[nt:,:]=(ph*Eb[:,None]).T/nrm[None,:]
    return B,xi

def metrics(Psi,xi,m=0):
    nt=len(xi); nrmF=float(np.linalg.norm(Psi,'fro')); n2=float(np.linalg.norm(Psi,2))
    A=np.abs(Psi)**2; tot=A.sum()
    dg=np.abs(np.diag(Psi))**2
    K=np.abs(np.arange(nt)[None,:]-np.arange(nt)[:,None])
    S=np.add.outer(np.arange(nt),np.arange(nt)); dist=np.minimum(np.abs(S),np.abs(S-nt))
    Aa=np.abs(Psi)**2
    out=dict(n2=n2, maxdiag=float(np.abs(np.diag(Psi)).max()),
             f_diag=float(dg.sum()/tot),
             f_band1=float(Aa[K<=1].sum()/tot), f_band2=float(Aa[K<=2].sum()/tot),
             f_band4=float(Aa[K<=4].sum()/tot), f_band8=float(Aa[K<=8].sum()/tot),
             f_anti=float(Aa[dist<=1].sum()/tot),
             banded={int(k):float(np.linalg.norm(Psi*(K<=k),2)) for k in [0,1,2,4,8,16,32,64]})
    return out

def winerr(Kt,ts,t0,W,tau,mode):
    dt=ts[1]-ts[0]; nt=len(ts); mm=int(round(tau/dt))
    if mm==0: return None
    I=np.where(np.abs(ts-t0)<=W/2)[0]
    if mode=='both':
        Ii=[i for i in I if i+mm<nt]; Jj=Ii
        if len(Ii)<4: return None
        A=Kt[np.ix_(Ii,Jj)]; Bm=Kt[np.ix_([i+mm for i in Ii],[j+mm for j in Jj])]
    elif mode=='opp':
        Ii=[i for i in I if i+mm<nt]; Jj=[j for j in I if j-mm>=0]
        if len(Ii)<4 or len(Jj)<4: return None
        A=Kt[np.ix_(Ii,Jj)]; Bm=Kt[np.ix_([i+mm for i in Ii],[j-mm for j in Jj])]
    else:
        Jj=[i for i in I if i+2*mm<nt]
        if len(Jj)<4: return None
        A=Kt[np.ix_(Jj,Jj)]; Bm=Kt[np.ix_([i+2*mm for i in Jj],[j+2*mm for j in Jj])]
    dd=np.linalg.norm(A,'fro')
    return float(np.linalg.norm(Bm-A,'fro')/dd) if dd>0 else None

if __name__=="__main__":
    import argparse
    ap=argparse.ArgumentParser(); ap.add_argument("--N",type=int,default=2986)
    ap.add_argument("--dt",type=float,default=0.1); ap.add_argument("--T",type=float,default=10.0)
    ap.add_argument("--out",default="")
    a=ap.parse_args(); N=a.N; d=load(N,a.dt,a.T)
    ts=d['ts']; nt=len(ts); dt=a.dt; alpha=float(d['alpha']); beta=float(d['beta'])
    den=d['den']; X0=math.log(N/2.); logN=math.log(N)
    X=(np.diag(np.ones(nt)),)  # placeholder
    M=dt*d['E']/den; Mh=0.5*(M+M.conj().T)
    ev=np.linalg.eigvalsh(Mh); nrm=float(abs(ev[int(np.argmax(np.abs(ev)))]))
    B,xi=basis(ts,alpha,beta); dxi=float(xi[1]-xi[0])
    print("N=%d  ||T||=%.6f  delta=%.6f  c=%.4f   X0=%.4f logN=%.4f dxi=%.4f"%(N,nrm,float(d['delta']),nrm/float(d['delta']),X0,logX:=logN,dxi))
    out=dict(N=N,norm=nrm,delta=float(d['delta']),X0=X0,logN=logN,dxi=dxi)
    print("\n== A. leakage-calibrated frequency kernel (plain DFT basis) ==")
    print("   piece  ||Psi||2  max|diag|  Fdiag  F|dk|<=1  <=2  <=4  <=8   Fanti")
    res={}
    for tag,XX in [("-D(control,exact Toeplitz)",-d['Dm']),("-K",-d['K']),("P",d['P']),("E=T",d['E'])]:
        Mp=dt*XX/den; Mp=0.5*(Mp+Mp.conj().T); Psi=B.conj().T@Mp@B
        m=metrics(Psi,xi); res[tag]=m
        print("   %-28s %8.4f %9.4f  %.3f  %.3f %.3f %.3f %.3f  %.4f"%(tag,m['n2'],m['maxdiag'],m['f_diag'],m['f_band1'],m['f_band2'],m['f_band4'],m['f_band8'],m['f_anti']))
    print("   banded norms ||mask_{|k'-k|<=m} Psi||:")
    for tag in res: print("     %-28s "%tag + " ".join("m=%d:%.4f"%(k,v) for k,v in res[tag]['banded'].items()))
    out['leakcal']=res
    print("\n== B. Gaussian-tapered basis (taper sigma=3, kills Dirichlet leakage) ==")
    tap=np.exp(-(ts/3.0)**2)
    Bt,xi2=basis(ts,alpha,beta,taper=tap)
    print("   piece  ||Psi_w||2  max|diag|  Fdiag  F<=1  F<=2  F<=4  F<=8")
    res2={}
    for tag,XX in [("-D(control)",-d['Dm']),("E=T",d['E'])]:
        Mp=dt*XX/den; Mp=0.5*(Mp+Mp.conj().T); Psi=Bt.conj().T@Mp@Bt
        m=metrics(Psi,xi2); res2[tag]=m
        print("   %-12s %9.4f %9.4f  %.3f  %.3f %.3f %.3f %.3f"%(tag,m['n2'],m['maxdiag'],m['f_diag'],m['f_band1'],m['f_band2'],m['f_band4'],m['f_band8']))
        print("      banded: "+" ".join("m=%d:%.4f"%(k,v) for k,v in m['banded'].items()))
    out['taper']=res2
    print("\n== C. band-edge compression vs diagonal symbol ==")
    for tag,XX in [("T",d['E'])]:
        Mp=dt*XX/den; Mp=0.5*(Mp+Mp.conj().T); Psi=B.conj().T@Mp@B
        for lo,hi,nm in [(X0,1e9,"high |xi|>X0"),(X0,X0+4,"core [X0,X0+4]"),(X0+2,1e9,"[X0+2,inf)"),(0,X0,"low")]:
            idx=np.where((np.abs(xi)>=lo)&(np.abs(xi)<hi))[0]
            if len(idx)<2: continue
            comp=np.linalg.norm(Psi[np.ix_(idx,idx)],2)
            dmax=np.abs(np.diag(Psi)[idx]).max()
            print("   %-18s nmodes=%3d  ||compression||=%.4f   max|diag|=%.4f   ratio=%.2f"%(nm,len(idx),comp,dmax,comp/max(dmax,1e-12)))
    print("\n== D. line-pair-corrected translation tests (4 line pairs, median) ==")
    Kp={nm:Xp/den for nm,Xp in [("P",d['P']),("-D",-d['Dm']),("-K",-d['K']),("E=T",d['E'])]}
    Kraw={nm:Xp for nm,Xp in [("P",d['P']),("-D",-d['Dm']),("-K",-d['K']),("E=T",d['E'])]}
    for nm in ["-D","-K","P","E=T"]:
        for which,Kd in [("raw(E only)",Kraw),("K=E/den",Kp)]:
            line=[]
            for tau in [0.2,0.5,1.0]:
                eb=[];eo=[];ec=[]
                for A in range(2):
                    for Bb in range(2):
                        Kt=Kd[nm][A*nt:(A+1)*nt, Bb*nt:(Bb+1)*nt]
                        for t0 in [-6.,-3.,0.,3.,6.]:
                            for W in [4.,8.]:
                                r1=winerr(Kt,ts,t0,W,tau,'both'); r2=winerr(Kt,ts,t0,W,tau,'opp'); r3=winerr(Kt,ts,t0,W,tau,'id')
                                if r1 is not None: eb.append(r1)
                                if r2 is not None: eo.append(r2)
                                if r3 is not None: ec.append(r3)
                line.append("tau=%.1f both=%.3f opp=%.3f ctrl=%.3f"%(tau,np.median(eb),np.median(eo),np.median(ec)))
            print("   %-5s %-12s "%(nm,which) + " | ".join(line))
    print("\n== E. position localisation (all lines) ==")
    for W in [1.,2.,4.,8.,20.]:
        I=np.where(np.abs(ts)<=W/2)[0]
        II=np.concatenate([I,nt+I]); sub=dt*Mh[np.ix_(II,II)]
        print("   W=%.0f ||P_W T P_W||=%.4f ratio=%.3f"%(W,float(np.linalg.norm(sub,2)),float(np.linalg.norm(sub,2))/nrm))
    if a.out: json.dump(out,open(a.out,'w'),indent=1,default=float); print("saved",a.out)
