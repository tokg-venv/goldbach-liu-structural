
import numpy as np, math, sys
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
N=22054; al=1.0/math.log(N); be=0.125; ag=0.1005; bg=1.8995
Lam=sieve_Lambda(int(1.2*N)+10); S=S_sing(N)
d=np.load('h3/shape_N22054.npz')
bn=d['bnodes']; bfull=np.concatenate([[0.0],d['b'],[0.0]])
Mbfull,_=build_Mb(bn,N,al,be)  # same grid -> interior
nfb=math.sqrt(float(bfull[1:-1]@band_mv(Mbfull,bfull[1:-1])))
print("nf(b)=",nfb)
def _A(u): return -(N**(-2*al)*u**(-2-2*al)/(2+2*al)+N**(-2*be)*u**(-2-2*be)/(2+2*be))
Aag=_A(ag); Htot=_A(bg)-Aag
def H(u): return _A(u)-Aag
# --- exact Green sup for this b
P=[];A=[]
R=bn[-1]
for m in range(2,int(R)):
    if math.gcd(m,N)!=1: continue
    lm=Lam[m]
    if lm==0: continue
    bm=float(np.interp(m,bn,bfull))
    if bm==0: continue
    dp=Lam[N+m]; dm=Lam[N-m]
    if dp!=0: P.append(1+m/N); A.append(lm*bm*dp*math.sqrt(1+m/N)/N)
    if dm!=0: P.append(1-m/N); A.append(-lm*bm*dm*math.sqrt(1-m/N)/N)
# J sources: 1-pt Gauss per b element
xq=np.polynomial.legendre.leggauss(1) if False else None
wm=0.5*(bn[:-1]+bn[1:]); wl=np.diff(bn)
bmid=0.5*(bfull[:-1]+bfull[1:])
for q in range(len(wm)):
    if bmid[q]==0.0: continue
    base=-S/N*wl[q]*bmid[q]
    for u,sgn in ((1.0+wm[q]/N,1.0),(1.0-wm[q]/N,-1.0)):
        P.append(u); A.append(base*sgn*math.sqrt(u))
P=np.array(P);A=np.array(A)
print("sources",len(P))
U=P[:,None];V=P[None,:]
Hmin=H(np.minimum(U,V));Hmax=H(np.maximum(U,V));K=Hmin*(Htot-Hmax)/Htot
val=float(A@K@A); Qex=math.sqrt(2*math.pi*val)/nfb
print("exact Q (correct J) =",Qex)
# variant: J with 2-pt Gauss
P2=list(P[:len(P)-2*len(wm)]); A2=list(A[:len(P)-2*len(wm)])
xg,wg=np.polynomial.legendre.leggauss(2)
for q in range(len(wm)):
    for j in range(2):
        w=wm[q]+0.5*wl[q]*xg[j]; ww=0.5*wl[q]*wg[j]
        bv=float(np.interp(w,bn,bfull))
        if bv==0: continue
        base=-S/N*ww*bv
        for u,sgn in ((1.0+w/N,1.0),(1.0-w/N,-1.0)):
            P2.append(u); A2.append(base*sgn*math.sqrt(u))
P2=np.array(P2);A2=np.array(A2)
U=P2[:,None];V=P2[None,:]
Hmin=H(np.minimum(U,V));Hmax=H(np.maximum(U,V));K2=Hmin*(Htot-Hmax)/Htot
Qex2=math.sqrt(2*math.pi*float(A2@K2@A2))/nfb
print("exact Q (2pt J) =",Qex2)
# FEM fixed-b sup with different psi grids
for nmid,nside in [(1001,51),(2001,101),(4001,201),(8001,401)]:
    un=psi_nodes(ag,bg,nmid,nside); Mg,_=build_Mg(un,N,al,be)
    C=build_C(N,bn,un,Lam,S,ngq=3)
    g=C.T@bfull[1:-1]
    sup=math.sqrt(float(g@band_solve(Mg,g)))
    print("  FEM nmid=%5d nside=%3d  Q=%.6f"%(nmid,nside,sup/nfb))
