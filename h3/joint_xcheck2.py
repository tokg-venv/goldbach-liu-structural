
import numpy as np, math, sys
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
for N in [30030,40026]:
    al=1.0/math.log(N); be=0.125; ag=0.1005; bg=1.8995
    Lam=sieve_Lambda(int(1.2*N)+10); S=S_sing(N)
    d=np.load('h3/shape2_N%d.npz'%N)
    bn=d['bnodes']; bfull=np.concatenate([[0.0],d['b'],[0.0]])
    Mb,_=build_Mb(bn,N,al,be)
    nfb=math.sqrt(float(bfull[1:-1]@band_mv(Mb,bfull[1:-1])))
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
    sig=float(d['sigma'][0])
    print("N=%d: FEM sigma=%.6f  exact-Green fixed-b Q=%.6f  rel.diff=%.2e  (sources %d, nf=%.5f)"%(N,sig,Qex,abs(Qex-sig)/sig,len(P),nfb))
