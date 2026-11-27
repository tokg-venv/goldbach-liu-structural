
import numpy as np, math, sys, time
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
from scipy.linalg import cholesky_banded, solve_banded

def make_bn(N,mode):
    R=math.floor(0.1*N)-1.0
    if mode=='base': return b_nodes(N)[0]
    if mode=='B':
        return np.concatenate([np.linspace(0.1,2.0,20,endpoint=False),np.linspace(2.0,10.0,33,endpoint=False),
                               np.linspace(10.0,20.0,21,endpoint=False),np.arange(20.0,R+1e-9,1.0)])
    if mode=='D':
        return np.concatenate([np.linspace(0.1,2.0,39,endpoint=False),np.linspace(2.0,10.0,65,endpoint=False),
                               np.linspace(10.0,20.0,41,endpoint=False),np.linspace(20.0,40.0,41,endpoint=False),
                               np.linspace(40.0,200.0,321,endpoint=False),np.arange(200.0,R+1e-9,1.0)])

def dense_top(N,bn,nmid=4001,nside=201,k=4,iters=300):
    al=1.0/math.log(N); be=0.125; ag=0.1005; bg=1.8995
    Lam=sieve_Lambda(int(1.2*N)+10); S=S_sing(N)
    un=psi_nodes(ag,bg,nmid,nside)
    Mb,_=build_Mb(bn,N,al,be); Mg,_=build_Mg(un,N,al,be)
    C=build_C(N,bn,un,Lam,S,ngq=3)
    Lb,LbT=band_L(Mb); Lg,LgT=band_L(Mg)
    Cd=C.toarray()
    Y=solve_banded((1,0),Lb,Cd)          # Lb^{-1} C
    Y=solve_banded((0,1),LgT,Y.T).T      # (Lb^{-1} C) Lg^{-T}
    nb,ng=Y.shape
    rng=np.random.default_rng(0)
    Q=rng.standard_normal((ng,k))
    Q,_=np.linalg.qr(Q)
    lam=None
    for it in range(iters):
        Z=Y.T@(Y@Q)                      # ng x k   Y^TY Q
        Q,_=np.linalg.qr(Z)
        T=Q.T@(Y.T@(Y@Q)); lam=np.linalg.eigvalsh(0.5*(T+T.T))
    return math.sqrt(lam[-1]), Y.shape
dl={22054:0.2447358468106496,30030:0.4323102395875476,40026:0.307030}
for N in [22054,30030,40026]:
    for mode in ['base','D']:
        t=time.time(); s,sh=dense_top(N,make_bn(N,mode))
        print("N=%6d %-5s dense sigma=%.6f Q/delta=%.4f shape=%s  %.1fs"%(N,mode,s,s/dl[N],sh,time.time()-t),flush=True)
