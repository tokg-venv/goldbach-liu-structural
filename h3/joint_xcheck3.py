
import numpy as np, math, sys, json
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
def make_bn(N):
    base=b_nodes(N)[0]
    ex=[np.arange(0.5,100.0,1.0), np.array([0.15,0.25,0.45,0.6,0.85,0.9,0.95]),
        np.arange(1.25,20.0,1.0), np.arange(100.5,200.0,1.0)]
    return np.unique(np.concatenate([base]+ex))
res={}
for N in [2986,4006,10006,14002,60060]:
    al=1.0/math.log(N); be=0.125; ag=0.1005; bg=1.8995
    Lam=sieve_Lambda(int(1.2*N)+10); S=S_sing(N)
    bn=make_bn(N); un=psi_nodes(ag,bg,3001,151)
    Mb,_=build_Mb(bn,N,al,be); Mg,_=build_Mg(un,N,al,be)
    C=build_C(N,bn,un,Lam,S,ngq=3)
    lam,Qv,it=joint_sup(C,Mb,Mg,k=8,iters=800,seed=1,tol=1e-13)
    lam=np.asarray(lam)[::-1]; Qv=Qv[:,::-1]; sig=math.sqrt(max(lam[0],0))
    d=Qv[:,0]; c=band_solve(Mb,C@d); nf=math.sqrt(float(c@band_mv(Mb,c)))
    bfull=np.concatenate([[0.0],c/nf,[0.0]])
    # exact Green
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
    Qex=math.sqrt(2*math.pi*float(A@K@A))/nf
    ab=np.abs(bfull); ii=np.where(ab>0.5*ab.max())[0]
    mstar=float(np.exp(np.mean(np.log(bn[ii]))))
    res[str(N)]=dict(FEM=sig,exact=Qex,reldiff=abs(Qex-sig)/sig,delta=delta_N(N),
                     mstar=mstar,tau_f=-math.log(mstar),atoms=len(P))
    print("N=%6d FEM=%.6f exact=%.6f rel=%.2e  Q/delta=%.4f  m*=%.2f tau_f=-log m*=%.2f"%(
        N,sig,Qex,abs(Qex-sig)/sig,sig/delta_N(N),mstar,-math.log(mstar)),flush=True)
json.dump(res,open('h3/xcheck_scanN.json','w'),indent=1)
