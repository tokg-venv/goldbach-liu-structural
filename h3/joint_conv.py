
import numpy as np, math, sys, time
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
def run(N,nmid,nside,nb_extra=None,seed=1,k=6,iters=400):
    al=1.0/math.log(N); be=0.125; ag=0.1005; bg=1.8995
    Lam=sieve_Lambda(int(1.2*N)+10); S=S_sing(N)
    bn,R=b_nodes(N)
    if nb_extra is not None:
        # refined grid near small m: spacing 0.1 in (0.1,2), 0.25 in (2,10), 0.5 in (10,20)
        bn=np.concatenate([np.linspace(0.1,2.0,20,endpoint=False),np.linspace(2.0,10.0,33,endpoint=False),
                           np.linspace(10.0,20.0,21,endpoint=False),np.arange(20.0,R+1e-9,1.0)])
    un=psi_nodes(ag,bg,nmid,nside)
    Mb,db=build_Mb(bn,N,al,be); Mg,dg=build_Mg(un,N,al,be)
    C=build_C(N,bn,un,Lam,S,ngq=3)
    lam,Qv,it=joint_sup(C,Mb,Mg,k=k,iters=iters,seed=seed)
    return math.sqrt(max(lam[-1],0)), C.shape, it, len(bn)
print("N=30030 grid convergence (sigma_1):")
for nmid,nside in [(1001,51),(2001,101),(4001,201),(6001,301),(8001,401)]:
    t=time.time(); s,sh,it,nb=run(30030,nmid,nside)
    print("  nmid=%5d nside=%3d  ng=%5d  sigma=%.6f  Q/delta=%.4f  nb=%d iters=%d %.1fs"%(nmid,nside,sh[1],s,s/0.4323102395875476,nb,it,time.time()-t))
print()
print("N=30030 b-grid refinement (nmid=4001,nside=201):")
for tag,extra in [("base",None),("refined-small-m",True)]:
    t=time.time(); s,sh,it,nb=run(30030,4001,201,nb_extra=extra)
    print("  %-16s sigma=%.6f  Q/delta=%.4f  nb=%d iters=%d %.1fs"%(tag,s,s/0.4323102395875476,nb,it,time.time()-t))
print()
print("seed stability (N=30030, nmid=4001,nside=201):")
for sd in [1,2,3]:
    s,sh,it,nb=run(30030,4001,201,seed=sd)
    print("  seed=%d sigma=%.6f"%(sd,s))
