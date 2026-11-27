
import numpy as np, math, sys, time
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
def make_bn(N,mode):
    R=math.floor(0.1*N)-1.0
    if mode=='base':
        return b_nodes(N)[0]
    if mode=='B':   # h=.1 in(0.1,2), .25 in(2,10), .5 in(10,20), 1 beyond
        return np.concatenate([np.linspace(0.1,2.0,20,endpoint=False),np.linspace(2.0,10.0,33,endpoint=False),
                               np.linspace(10.0,20.0,21,endpoint=False),np.arange(20.0,R+1e-9,1.0)])
    if mode=='C':   # h=.05 in(.1,2), .125 in(2,10), .25 in(10,20), .5 in(20,40), 1 beyond
        return np.concatenate([np.linspace(0.1,2.0,39,endpoint=False),np.linspace(2.0,10.0,65,endpoint=False),
                               np.linspace(10.0,20.0,41,endpoint=False),np.linspace(20.0,40.0,41,endpoint=False),
                               np.arange(40.0,R+1e-9,1.0)])
    if mode=='D':   # refine large m too: .5 for 40..200, 1 beyond
        return np.concatenate([np.linspace(0.1,2.0,39,endpoint=False),np.linspace(2.0,10.0,65,endpoint=False),
                               np.linspace(10.0,20.0,41,endpoint=False),np.linspace(20.0,40.0,41,endpoint=False),
                               np.linspace(40.0,200.0,321,endpoint=False),np.arange(200.0,R+1e-9,1.0)])
def run(N,bn,ag=0.1005,bg=1.8995,nmid=4001,nside=201,seed=1):
    al=1.0/math.log(N); be=0.125
    Lam=sieve_Lambda(int(1.2*N)+10); S=S_sing(N)
    un=psi_nodes(ag,bg,nmid,nside)
    Mb,_=build_Mb(bn,N,al,be); Mg,_=build_Mg(un,N,al,be)
    C=build_C(N,bn,un,Lam,S,ngq=3)
    lam,Qv,it=joint_sup(C,Mb,Mg,k=6,iters=500,seed=seed)
    return math.sqrt(max(lam[-1],0)),C.shape,it
dl={22054:0.2447358468106496,30030:0.4323102395875476,40026:0.307030}
print("b-grid convergence:")
for N in [22054,30030,40026]:
    for mode in ['base','B','C','D']:
        bn=make_bn(N,mode); t=time.time()
        s,sh,it=run(N,bn)
        print("  N=%6d %-5s nb=%4d ng=%5d sigma=%.6f Q/delta=%.4f iters=%d %.1fs"%(N,mode,sh[0],sh[1],s,s/dl[N],it,time.time()-t),flush=True)
