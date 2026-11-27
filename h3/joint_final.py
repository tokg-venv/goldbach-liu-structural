
import numpy as np, math, sys, time, json
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
def make_bn(N,level):
    base=b_nodes(N)[0]
    if level==0: return base
    R=math.floor(0.1*N)-1.0
    ex=[np.arange(0.5,100.0,1.0), np.array([0.15,0.25,0.45,0.6,0.85,0.9,0.95])]
    if level>=2: ex += [np.arange(1.25,20.0,1.0), np.arange(100.5,200.0,1.0)]
    if level>=3: ex += [np.arange(200.5,600.0,1.0)]
    return np.unique(np.concatenate([base]+ex))
dl={}
def delta(N):
    if N not in dl: dl[N]=delta_N(N)
    return dl[N]
res={}
for N in [22054,30030,40026]:
    for lev in [0,1,2,3]:
        bn=make_bn(N,lev)
        assert abs(bn[0]-0.1)<1e-12
        # every integer 2..min(R) must be a node
        R=math.floor(0.1*N)-1.0
        miss=[m for m in range(2,int(R)) if np.min(np.abs(bn-m))>1e-9]
        al=1.0/math.log(N); be=0.125; ag=0.1005; bg=1.8995
        Lam=sieve_Lambda(int(1.2*N)+10); S=S_sing(N)
        un=psi_nodes(ag,bg,4001,201)
        Mb,_=build_Mb(bn,N,al,be); Mg,_=build_Mg(un,N,al,be)
        C=build_C(N,bn,un,Lam,S,ngq=3)
        t=time.time(); lam,Qv,it=joint_sup(C,Mb,Mg,k=8,iters=800,seed=1,tol=1e-13)
        lam=np.asarray(lam)[::-1]; Qv=Qv[:,::-1]
        s=math.sqrt(max(lam[0],0))
        d=Qv[:,0]; c=band_solve(Mb,C@d)
        B=float(c@(C@d)); be_c=float(c@band_mv(Mb,c)); be_d=float(d@band_mv(Mg,d))
        res[(N,lev)]=dict(N=N,level=lev,sigma=s,Q_over_delta=s/delta(N),nb=len(bn)-2,ng=C.shape[1],
                          nnz=int(C.nnz),iters=int(it),B=B,be_c=be_c,be_d=be_d,miss_int=len(miss),time=time.time()-t)
        print("N=%6d lev=%d nb=%4d nnz=%5d sigma=%.6f Q/delta=%.4f (B=%.6f be_c=%.6f be_d=%.3f) iters=%d %.1fs"%(
            N,lev,len(bn)-2,C.nnz,s,s/delta(N),B,be_c,be_d,it,time.time()-t),flush=True)
        if lev==2:
            np.savez('h3/shape2_N%d.npz'%N,bnodes=bn,b=(c/math.sqrt(be_c)),un=un,psi=d,sigma=np.array([s]),lams=lam[:8])
json.dump({("%d_%d"%k):v for k,v in res.items()},open('h3/joint_results.json','w'),indent=1,default=float)
print("saved")
