
"""h9/analyze3.py -- Gate: microlocal structure of T_N at the band edge (final).

Objects:
  M = dt*E/den                      discrete operator (validated, reproduces baseline)
  B                                 admissible H^2 basis, Euclidean-orthonormal (B^H B = I)
  Psi = B^H (M+M^H)/2 B             exact frequency-space kernel  Psi_{k',k}, xi signed DFT freq
  Kt = E/den                        position-space kernel  K(s_i, bar z_j)

Tests:
  T1 frequency kernel: diagonal(Toeplitz/symbol) vs anti-diagonal(Hankel) vs off  mass + banded norms
  T2 literal window invariance: K(t+tau,t'+tau) and K(t+tau,t'-tau) vs K(t,t')
  T3 local symbol sup: max_{t0,xi0} |sigma(t0,xi0)| (Toeplitz and Hankel versions) vs ||T||
  T4 position-space localisation: ||P_W T P_W|| for t-windows vs global norm
"""
import sys, os, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
import numpy as np

def load(N, dt=0.1, T=10.0):
    z = np.load(os.path.join(ROOT,"h9","data","kern_N%d_dt%g_T%g.npz" % (N, dt, T)))
    return {k: z[k] for k in z.files}

def admissible_basis(ts, alpha, beta):
    nt=len(ts); L=nt*(ts[1]-ts[0]); k=np.arange(nt)
    xi=np.where(k<=(nt-1)//2, 2*np.pi*k/L, 2*np.pi*(k-nt)/L)
    Ea=np.exp(alpha*xi); Eb=np.exp(beta*xi)
    nrm=np.sqrt(nt*(Ea**2+Eb**2))
    ph=np.exp(1j*np.outer(xi,ts))
    B=np.zeros((2*nt,nt),dtype=complex)
    B[:nt,:]=(ph*Ea[:,None]).T/nrm[None,:]
    B[nt:,:]=(ph*Eb[:,None]).T/nrm[None,:]
    return B,xi

def anti_index(xi):
    amap={}
    for k in range(len(xi)):
        kp=int(np.argmin(np.abs(xi+xi[k])))
        if abs(xi[kp]+xi[k])<1e-9: amap[k]=kp
    return amap

def metrics(Psi,xi,X0):
    nt=len(xi); nrmF=float(np.linalg.norm(Psi,'fro')); n2=float(np.linalg.norm(Psi,2))
    dg=np.diag(Psi).copy(); amap=anti_index(xi)
    anti=np.zeros_like(Psi)
    for k,kp in amap.items(): anti[kp,k]=Psi[kp,k]
    off=Psi-np.diag(dg)-anti
    fr=lambda W: float(np.linalg.norm(W,'fro')/nrmF) if nrmF>0 else 0.0
    act=int((np.abs(xi)<2.5*X0).sum()); nact=act*act
    out=dict(n2=n2,fro=nrmF,dg=fr(np.diag(dg)),anti=fr(anti),off=fr(off),maxdiag=float(np.abs(dg).max()),
             ref_dg=nt/max(nact,1),ref_anti=len(amap)/max(nact,1))
    K=np.abs(np.arange(nt)[None,:]-np.arange(nt)[:,None])
    out['banded']={int(m):float(np.linalg.norm(Psi*(K<=m),2)) for m in [0,1,2,4,8,16,32,64,100]}
    S=np.add.outer(np.arange(nt),np.arange(nt)); dist=np.minimum(np.abs(S),np.abs(S-nt))
    out['adiag']={int(m):float(np.linalg.norm(Psi*(dist<=m),2)) for m in [0,1,2,4,8,16,32,64]}
    out['schur']=float(np.sqrt(np.abs(Psi).sum(0).max()*np.abs(Psi).sum(1).max()))
    out['nuc_over_2']=float(np.linalg.norm(Psi,'nuc')/2)
    return out, dg, anti, off

def window_test(Kt, ts, t0, W, tau, mode):
    dt=ts[1]-ts[0]; nt=len(ts); m=int(round(tau/dt))
    if m==0: return None
    I=np.where(np.abs(ts-t0)<=W/2)[0]
    if mode=='both':
        Ii=[i for i in I if i+m<nt]; Jj=Ii
        if len(Ii)<4: return None
        A=Kt[np.ix_(Ii,Jj)]; Bm=Kt[np.ix_([i+m for i in Ii],[j+m for j in Jj])]
    elif mode=='opp':
        Ii=[i for i in I if i+m<nt]; Jj=[j for j in I if j-m>=0]
        if len(Ii)<4 or len(Jj)<4: return None
        A=Kt[np.ix_(Ii,Jj)]; Bm=Kt[np.ix_([i+m for i in Ii],[j-m for j in Jj])]
    else:  # 'id' identity control: compare window with adjacent nonoverlapping window (same size)
        Jj=[i for i in I if i+2*m<nt]
        if len(Jj)<4: return None
        A=Kt[np.ix_(Jj,Jj)]; Bm=Kt[np.ix_([i+2*m for i in Jj],[j+2*m for j in Jj])]
    dd=np.linalg.norm(A,'fro')
    return float(np.linalg.norm(Bm-A,'fro')/dd) if dd>0 else None

def local_symbol(Kt, ts, xi0, W, t0):
    """Toeplitz symbol estimate: sum_{ij in window} phi_i phi_j K_ij e^{-i xi0 (t_i-t_j)} / sum phi_i^2."""
    I=np.where(np.abs(ts-t0)<=W/2)[0]
    u=(ts[I]-t0)/(W/2)
    phi=np.cos(np.pi*u/2)**2
    A=Kt[np.ix_(I,I)]
    dtt=(ts[I][:,None]-ts[I][None,:])
    Wt=np.outer(phi,phi)
    sT=float(np.abs((A*Wt*np.exp(-1j*xi0*dtt)).sum())/Wt.sum())
    dts=(ts[I][:,None]+ts[I][None,:]-2*t0)
    sH=float(np.abs((A*Wt*np.exp(-1j*xi0*dts)).sum())/Wt.sum())
    return sT,sH

if __name__=="__main__":
    import argparse
    ap=argparse.ArgumentParser(); ap.add_argument("--N",type=int,default=2986)
    ap.add_argument("--dt",type=float,default=0.1); ap.add_argument("--T",type=float,default=10.0)
    ap.add_argument("--out",default="")
    a=ap.parse_args(); N=a.N; d=load(N,a.dt,a.T)
    ts=d['ts']; nt=len(ts); alpha=float(d['alpha']); beta=float(d['beta']); dt=a.dt
    den=d['den']; X0=math.log(N/2.0); logN=math.log(N)
    B,xi=admissible_basis(ts,alpha,beta); dxi=float(xi[1]-xi[0])
    print("N=%d alpha=%.5f beta=%.4f dt=%g T=%g nt=%d"%(N,alpha,beta,dt,a.T,nt))
    print("check B^H B - I: %.2e" % np.abs(B.conj().T@B-np.eye(nt)).max())
    M=dt*d['E']/den; Mh=0.5*(M+M.conj().T)
    ev=np.linalg.eigvalsh(Mh); ia=int(np.argmax(np.abs(ev))); nrm=float(abs(ev[ia]))
    MP=B.conj().T@Mh@B
    print("||T||=%.6f  ||Psi||=%.6f  (baseline 6pt table)   delta=%.6f c=%.4f"%(nrm,float(np.linalg.norm(MP,2)),float(d['delta']),nrm/float(d['delta'])))
    print("X0=log(N/2)=%.4f  logN=%.4f  dxi=%.4f  X0/dxi=%.1f"%(X0,logN,dxi,X0/dxi))
    out=dict(N=N,norm=nrm,delta=float(d['delta']),X0=X0,logN=logN,dxi=dxi,pieces={})
    print("\n===== T1. frequency-space kernel Psi_{k'k}: structure =====")
    print("   piece    ||Psi||2   max|diag|   diag   anti   off   [uniform ref diag=%.4f anti=%.4f]"%(
        nt/(int((np.abs(xi)<2.5*X0).sum())**2), len(anti_index(xi))/(int((np.abs(xi)<2.5*X0).sum())**2)))
    for tag,X in [("P",d['P']),("-D",-d['Dm']),("-K",-d['K']),("E=T",d['E'])]:
        Mp=dt*X/den; Mp=0.5*(Mp+Mp.conj().T); Psi=B.conj().T@Mp@B
        m,dg,anti,off=metrics(Psi,xi,X0); out['pieces'][tag]=m
        print("   %-6s %10.5f  %9.5f  %.4f %.4f %.4f"%(tag,m['n2'],m['maxdiag'],m['dg'],m['anti'],m['off']))
    print("\n   banded(||Psi masked to |k'-k|<=m||) and antidiag(||Psi masked to dist to xi'=-xi <=m||):")
    for tag in ["E=T","P","-D","-K"]:
        m=out['pieces'][tag]
        print("   %-6s banded: %s"%(tag," ".join("m=%d:%.4f"%(k,v) for k,v in m['banded'].items())))
        print("   %-6s anti  : %s"%("",  " ".join("m=%d:%.4f"%(k,v) for k,v in m['adiag'].items())))
        print("   %-6s schur=%.3f  nuclear/2=%.3f"%("",m['schur'],m['nuc_over_2']))
    # ---- T2 literal window invariance ----
    print("\n===== T2. literal window test (position-space kernel K=E/den) =====")
    Kt={nm:(X/den) for nm,X in [("P",d['P']),("-D",-d['Dm']),("-K",-d['K']),("E=T",d['E'])]}
    wt={}
    for nm in ["-D","-K","P","E=T"]:
        rows=[]
        for t0 in [-6.,-3.,0.,3.,6.]:
            for W in [2.,4.,8.]:
                r={}
                for tau in [0.2,0.5,1.0,2.0]:
                    r[tau]=(window_test(Kt[nm],ts,t0,W,tau,'both'),window_test(Kt[nm],ts,t0,W,tau,'opp'),
                            window_test(Kt[nm],ts,t0,W,tau,'id'))
                rows.append((t0,W,r))
        wt[nm]=rows
    for nm in ["-D","-K","P","E=T"]:
        print(" %s: err_both / err_opp / ctrl(nonoverlap same-size) [median over t0, W in {4,8}, tau<=1]"%nm)
        for tau in [0.2,0.5,1.0,2.0]:
            eb=[];eo=[];ec=[]
            for t0,W,r in wt[nm]:
                if W<4: continue
                rb,ro,rc=r[tau]
                if rb is not None: eb.append(rb)
                if ro is not None: eo.append(ro)
                if rc is not None: ec.append(rc)
            print("   tau=%.1f: both=%.3f  opp=%.3f  ctrl=%.3f"%(tau,np.median(eb),np.median(eo),np.median(ec)))
        out.setdefault('window',{})[nm]={}
    out['window']={nm:{("tau%g"%tau):[float(np.median([r[tau][0] for t0,W,r in wt[nm] if W>=4])),
                                         float(np.median([r[tau][1] for t0,W,r in wt[nm] if W>=4])),
                                         float(np.median([r[tau][2] for t0,W,r in wt[nm] if W>=4]))] for tau in [0.2,0.5,1.0,2.0]} for nm in wt}
    # ---- T3 local symbol sup ----
    print("\n===== T3. local symbol sup over (t0, xi0) [Toeplitz vs Hankel convention] =====")
    Ke=Kt["E=T"]; KeP=Kt["P"]; 
    xi0s=np.arange(-16,16.001,0.5)
    for W in [2.,4.,8.]:
        st=[];sh=[]
        for t0 in [-6.,-3.,0.,3.,6.]:
            for xi0 in xi0s:
                sT,sH=local_symbol(Ke,ts,xi0,W,t0); st.append(sT); sh.append(sH)
        print("  W=%.0f: sup|sigma_T|=%.4f  sup|sigma_H|=%.4f   (||T||=%.4f)"%(W,max(st),max(sh),nrm))
        out.setdefault('localsym',{})["W%g"%W]=dict(supT=float(max(st)),supH=float(max(sh)))
    # ---- T4 position localisation ----
    print("\n===== T4. position-space localisation: ||P_W T P_W|| / ||T|| =====")
    for W in [1.,2.,4.,8.,20.]:
        I=np.where(np.abs(ts)<=W/2)[0]
        sub=dt*Mh[np.ix_(I,I)]
        print("  W=%.0f  ||P_W T P_W||=%.4f  ratio=%.3f"%(W,float(np.linalg.norm(sub,2)),float(np.linalg.norm(sub,2))/nrm))
    # ---- mass map + eigenvector ----
    edges=np.array([0,2,4,6,X0,9,12,16,32]); nb=len(edges)-1
    ixi=np.clip(np.digitize(np.abs(xi),edges)-1,0,nb-1)
    A=np.abs(MP)**2; tot=A.sum()
    print("\n===== 2-D mass map |Psi_k'k|^2 / total, rows=|xi'|, cols=|xi| (T) =====")
    print("      "+"".join("%9.2f"%((edges[b]+edges[b+1])/2) for b in range(nb)))
    for aa in range(nb):
        print("%5.2f "%((edges[aa]+edges[aa+1])/2)+"".join("%9.4f"%(A[np.ix_(ixi==aa,ixi==bb)].sum()/tot) for bb in range(nb)))
    w,V=np.linalg.eigh(MP); it=int(np.argmax(np.abs(w))); psi=V[:,it]
    prof=np.abs(psi)**2; prof/=prof.sum()
    print("\ntop eigvec lam=%.6f  energy by |xi| bin:"%w[it])
    print("   "+" ".join("[%g,%g):%.3f"%(edges[b],edges[b+1],prof[ixi==b].sum()) for b in range(nb)))
    q=np.abs(np.conj(psi)[:,None]*MP*psi[None,:]); q/=q.sum()
    print("quadratic-form contribution map |psi_k' Psi psi_k|:")
    print("      "+"".join("%9.2f"%((edges[b]+edges[b+1])/2) for b in range(nb)))
    for aa in range(nb):
        print("%5.2f "%((edges[aa]+edges[aa+1])/2)+"".join("%9.4f"%(q[np.ix_(ixi==aa,ixi==bb)].sum()) for bb in range(nb)))
    out['eig_top']=float(w[it]); out['prof']=[float(prof[ixi==b].sum()) for b in range(nb)]
    if a.out: json.dump(out,open(a.out,'w'),indent=1,default=float); print("saved",a.out)
