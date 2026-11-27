
import numpy as np, math, sys, json
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
def make_bn(N):
    base=b_nodes(N)[0]
    ex=[np.arange(0.5,100.0,1.0), np.array([0.15,0.25,0.45,0.6,0.85,0.9,0.95]),
        np.arange(1.25,20.0,1.0), np.arange(100.5,200.0,1.0)]
    return np.unique(np.concatenate([base]+ex))
out={}
Tn={2986:0.6210,4006:0.5538,10006:0.3716,14002:0.3382,22054:0.2843,30030:0.3485}
for N in [2986,4006,10006,14002,22054,30030,40026,60060]:
    al=1.0/math.log(N); be=0.125; ag=0.1005; bg=1.8995
    Lam=sieve_Lambda(int(1.2*N)+10); S=S_sing(N)
    bn=make_bn(N); un=psi_nodes(ag,bg,3001,151)
    Mb,_=build_Mb(bn,N,al,be); Mg,_=build_Mg(un,N,al,be)
    C=build_C(N,bn,un,Lam,S,ngq=3)
    lam,Qv,it=joint_sup(C,Mb,Mg,k=8,iters=800,seed=1,tol=1e-13)
    lam=np.asarray(lam)[::-1]; Qv=Qv[:,::-1]; sig=math.sqrt(max(lam[0],0))
    d=Qv[:,0]; c=band_solve(Mb,C@d); nf=math.sqrt(float(c@band_mv(Mb,c)))
    bfull=np.concatenate([[0.0],c/nf,[0.0]]); bint=bfull[1:-1]
    nfb=math.sqrt(float(bint@band_mv(Mb,bint)))
    # exact Green (fixed b)
    def _A(u): return -(N**(-2*al)*u**(-2-2*al)/(2+2*al)+N**(-2*be)*u**(-2-2*be)/(2+2*be))
    Aag=_A(ag); Htot=_A(bg)-Aag
    def H(u): return _A(u)-Aag
    P=[];A=[]
    for m in range(2,int(bn[-1])):
        if math.gcd(m,N)!=1: continue
        lm=Lam[m]
        if lm==0: continue
        bm=float(np.interp(m,bn,bfull))
        if bm==0: continue
        dp=Lam[N+m]; dm=Lam[N-m]
        if dp!=0: P.append(1+m/N); A.append(lm*bm*dp*math.sqrt(1+m/N)/N)
        if dm!=0: P.append(1-m/N); A.append(-lm*bm*dm*math.sqrt(1-m/N)/N)
    wm=0.5*(bn[:-1]+bn[1:]); wl=np.diff(bn); bmid=0.5*(bfull[:-1]+bfull[1:])
    for q in range(len(wm)):
        if bmid[q]==0.0: continue
        base=-S/N*wl[q]*bmid[q]
        for u,sgn in ((1.0+wm[q]/N,1.0),(1.0-wm[q]/N,-1.0)):
            P.append(u); A.append(base*sgn*math.sqrt(u))
    P=np.array(P);A=np.array(A)
    U=P[:,None];V=P[None,:]
    Hmin=H(np.minimum(U,V));Hmax=H(np.maximum(U,V));K=Hmin*(Htot-Hmax)/Htot
    Qex=math.sqrt(2*math.pi*float(A@K@A))/nfb
    ab=np.abs(bfull); ii=np.where(ab>0.5*ab.max())[0]
    mstar=float(np.exp(np.mean(np.log(bn[ii]))))
    g=np.sqrt(un)*np.concatenate([[0.0],d,[0.0]]); ag_=np.abs(g); jj=np.where(ag_>0.5*ag_.max())[0]
    dl=delta_N(N)
    out[str(N)]=dict(N=N,delta=dl,Q=sig,Q_over_delta=sig/dl,
        Tn=Tn.get(N),Q_over_Tn=(sig/Tn[N] if N in Tn else None),
        sigma2=math.sqrt(max(lam[1],0)),sigma3=math.sqrt(max(lam[2],0)),
        exact_green=Qex,rel_diff=abs(Qex-sig)/sig,
        m_star=mstar,tau_f=-math.log(mstar),b50=[float(bn[ii].min()),float(bn[ii].max())],
        HM50=float((bn[ii].max()-bn[ii].min())/((bn[ii].max()+bn[ii].min())/2)),
        b_peak_m=float(bn[int(np.argmax(ab))]),b_peak=float(ab.max()),
        g50=[float(un[jj].min()),float(un[jj].max())],n_atoms=int(len(P)),
        tau_g=[-math.log(N*1.8995),-math.log(N*0.1005)],
        nb=int(C.shape[0]),ng=int(C.shape[1]),iters=int(it))
    print("N=%6d Q=%.6f Q/d=%.4f Q/|T|=%.3f  exact/FEM rel=%.1e  m*=%.2f tau_f=%.2f  b50=[%.2f,%.1f] g50=[%.3f,%.3f]"%(
        N,sig,sig/dl,(sig/Tn[N] if N in Tn else float('nan')),abs(Qex-sig)/sig,mstar,-math.log(mstar),bn[ii].min(),bn[ii].max(),un[jj].min(),un[jj].max()),flush=True)
json.dump(out,open('h3/joint_summary.json','w'),indent=1)
qs=[v['Q_over_delta'] for v in out.values()]
print("\nmax Q/delta=%.4f  median=%.4f  min=%.4f  at N=%s"%(max(qs),float(np.median(qs)),min(qs),max(out,key=lambda k:out[k]['Q_over_delta'])))
print("max Q/|T_N|=%.3f"%max(v['Q_over_Tn'] for v in out.values() if v['Q_over_Tn']))
print("max rel diff exact-vs-FEM=%.2e"%max(v['rel_diff'] for v in out.values()))
