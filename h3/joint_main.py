
import numpy as np, math, json, sys, time
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
t0=time.time(); OUT={}
def log(*a): print(*a, flush=True)

# ---------------- validation: fixed C-inf bump b on [M,2M], N=30030, exact Green vs FEM
log("=== VALIDATION: fixed C-inf bump b=[M,2M], N=30030 (psi-FEM vs exact Green) ===")
from certify.riesz_f import FFun, bump_b, norm_formula
N=30030; al=1.0/math.log(N); be=0.125; ag=0.1005; bg=1.8995; M=N/20.0
Lam=sieve_Lambda(int(1.2*N)+10); S=S_sing(N)
bn,R=b_nodes(N); un=psi_nodes(ag,bg,3001,151)
Mb,db=build_Mb(bn,N,al,be); Mg,dg=build_Mg(un,N,al,be)
C=build_C(N,bn,un,Lam,S,ngq=3)
bfull=bump_b(bn,M,2*M); coef=bfull[1:-1]
g=C.T@coef
val_fem=float(g@band_solve(Mg,g)); nf2_fem=float(coef@band_mv(Mb,coef))
Q_fem=math.sqrt(val_fem)/math.sqrt(nf2_fem)
log("  FEM:   Q=%.6f nf=%.4f  (nb=%d ng=%d nnz=%d)"%(Q_fem,math.sqrt(nf2_fem),C.shape[0],C.shape[1],C.nnz))
# exact: smooth bump, global Gauss 1000 for J
P=[];A=[]
for m in range(2,int(R)):
    if math.gcd(m,N)!=1: continue
    lm=Lam[m]
    if lm==0: continue
    bm=float(bump_b(np.array([float(m)]),M,2*M)[0])
    if bm==0: continue
    dp=Lam[N+m]; dm=Lam[N-m]
    if dp!=0: P.append(1+m/N); A.append(lm*bm*dp*math.sqrt(1+m/N)/N)
    if dm!=0: P.append(1-m/N); A.append(-lm*bm*dm*math.sqrt(1-m/N)/N)
xg,wg=np.polynomial.legendre.leggauss(1000)
w=0.5*M*xg+1.5*M; wt=0.5*M*wg; bw=bump_b(w,M,2*M)
for q in range(1000):
    base=-S/N*wt[q]*bw[q]
    for u,sgn in ((1+w[q]/N,1.0),(1-w[q]/N,-1.0)): P.append(u); A.append(base*sgn*math.sqrt(u))
P=np.array(P); A=np.array(A)
def _A(u,al,be,N):
    return -(N**(-2*al)*u**(-2-2*al)/(2+2*al)+N**(-2*be)*u**(-2-2*be)/(2+2*be))
Aag=_A(ag,al,be,N); Htot=_A(bg,al,be,N)-Aag
def H(u): return _A(u,al,be,N)-Aag
U=P[:,None]; V=P[None,:]
Hmin=H(np.minimum(U,V)); Hmax=H(np.maximum(U,V)); K=Hmin*(Htot-Hmax)/Htot
val_ex=float(A@K@A); nf2_ex=norm_formula(FFun(N,M,2*M),N,al,be)
Q_ex=math.sqrt(2*math.pi*val_ex)/math.sqrt(nf2_ex)
log("  EXACT: Q=%.6f nf=%.4f  rel.diff=%.2e  [h2/d Q_opt(wide,J=0)=0.011650]"%(Q_ex,math.sqrt(nf2_ex),abs(Q_fem-Q_ex)/Q_ex))
OUT['validation']=dict(Q_fem=Q_fem,Q_exact=Q_ex,reldiff=abs(Q_fem-Q_ex)/Q_ex,nf_fem=math.sqrt(nf2_fem),nf_exact=math.sqrt(nf2_ex))
log("  %.1fs"%(time.time()-t0))

# ---------------- main
log(""); log("=== MAIN: joint (b,g) sup = sigma_1  (Qmax) ===")
rows=[]
for N in [22054,30030,40026]:
    t1=time.time()
    al=1.0/math.log(N); be=0.125; ag=0.1005; bg=1.8995
    Lam=sieve_Lambda(int(1.2*N)+10); S=S_sing(N)
    bn,R=b_nodes(N); un=psi_nodes(ag,bg,4001,201)
    Mb,db=build_Mb(bn,N,al,be); Mg,dg=build_Mg(un,N,al,be)
    C=build_C(N,bn,un,Lam,S,ngq=3)
    lam,Qv,it=joint_sup(C,Mb,Mg,k=6,iters=400,seed=1)
    lam=np.asarray(lam)[::-1]; Qv=Qv[:,::-1]
    sig=[math.sqrt(max(x,0.0)) for x in lam]
    d=Qv[:,0]; c=band_solve(Mb,C@d)
    be_c=float(c@band_mv(Mb,c)); be_d=float(d@band_mv(Mg,d)); B=float(c@(C@d))
    nf=math.sqrt(be_c); dl=delta_N(N)
    log("  N=%6d sig=%.5f (2nd %.5f) iters=%d nf=%.4f delta=%.6f Q/delta=%.4f B=%.5f be_d=%.5f nnz=%d %.1fs"%(
        N,sig[0],sig[1],it,nf,dl,sig[0]/dl,B,be_d,C.nnz,time.time()-t1))
    rows.append(dict(N=N,sigma=sig[:5],nf=nf,delta=dl,Q=sig[0],Q_over_delta=sig[0]/dl,
                     B=B,be_c=be_c,be_d=be_d,nb=C.shape[0],ng=C.shape[1],nnz=int(C.nnz)))
    OUT[f'N{N}']=rows[-1]
    np.savez('h3/shape_N%d.npz'%N,bnodes=bn,b=(c/nf),un=un,psi=d,sigma=np.array(sig[:5]))
log("")
for r in rows: log("  N=%6d Q=%.6f delta=%.6f Q/delta=%.3f"%(r['N'],r['Q'],r['delta'],r['Q_over_delta']))
json.dump(OUT,open('h3/joint_results.json','w'),indent=1,default=float)
log("total %.1fs"%(time.time()-t0))