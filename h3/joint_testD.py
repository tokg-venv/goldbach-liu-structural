
import numpy as np, math, sys, time
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
N=22054; al=1.0/math.log(N); be=0.125; ag=0.1005; bg=1.8995; R=math.floor(N/10)-1.0
Lam=sieve_Lambda(int(1.2*N)+10); S=S_sing(N)
# mode D grid
bn=np.concatenate([np.linspace(0.1,2.0,39,endpoint=False),np.linspace(2.0,10.0,65,endpoint=False),
                   np.linspace(10.0,20.0,41,endpoint=False),np.linspace(20.0,40.0,41,endpoint=False),
                   np.linspace(40.0,200.0,321,endpoint=False),np.arange(200.0,R+1e-9,1.0)])
print("nb",len(bn)-2,"first nodes",bn[:8],"diff min/max",np.diff(bn).min(),np.diff(bn).max())
un=psi_nodes(ag,bg,4001,201)
Mb,_=build_Mb(bn,N,al,be); Mg,_=build_Mg(un,N,al,be)
C=build_C(N,bn,un,Lam,S,ngq=3)
print("C shape",C.shape,"nnz",C.nnz)
# base optimal b interpolated
d=np.load('h3/shape_N22054.npz'); bnb=d['bnodes']; bfull=np.concatenate([[0.0],d['b'],[0.0]])
bi=np.interp(bn,bnb,bfull); bi[0]=0; bi[-1]=0
nfi=math.sqrt(float(bi[1:-1]@band_mv(Mb,bi[1:-1])))
g=C.T@bi[1:-1]; supi=math.sqrt(float(g@band_solve(Mg,g)))
print("interpolated base-optimal b: nf=%.6f Q=%.6f  (base sigma=0.10612)"%(nfi,supi/nfi))
# joint sup with more iterations, k=12
for k,it,tol in [(6,2000,0.0),(12,2000,0.0),(24,2000,0.0)]:
    t=time.time(); lam,Qv,nit=joint_sup(C,Mb,Mg,k=k,iters=it,seed=1,tol=tol)
    print("  k=%2d iters_done=%d sigma=%.6f  top5=%s  %.1fs"%(k,nit,math.sqrt(lam[-1]),np.round(np.sqrt(lam[::-1][:5]),5),time.time()-t))
