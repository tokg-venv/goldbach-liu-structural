"""h4/split_fem.py -- h3's exact identity-based FEM supremum, but with the layout split c generalised.
Family:  f supported in u in (0,c)  <=> b supported in m in (0,cN)   [u=m/N]
         g supported in u in (c+eps, 2-c-eps)                        [K-condition b_f+b_g<=2]
h3 used only c=0.1005 (i.e. the widest g-window (0.1005,1.8995)).
"""
import sys, os, math, json
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0,ROOT); sys.path.insert(0,ROOT+"/h3")
import numpy as np
import joint_lib as JL

def b_nodes_c(N,c):
    R=c*N
    if R<=20.5:
        nodes=[0.10,0.15,0.20,0.25,0.35,0.50,0.70]
        nodes+=list(np.arange(1.0,R-1e-9,0.25))
        nodes.append(R)
        return np.unique(np.array(nodes,float)),R
    base=list(np.array([0.10,0.15,0.20,0.25,0.35,0.50,0.70]))
    base+=list(np.arange(1.0,20.0+1e-9,0.5))
    base+=list(np.arange(21.0,min(R,100.0)-1e-9,1.0))
    base+=list(np.arange(101.0,R-1e-9,1.0)) if R>101 else []
    base.append(R)
    ex=[np.arange(0.5,100.0,1.0), np.array([0.85,0.9,0.95]),
        np.arange(1.25,20.0,1.0), np.arange(100.5,min(R,200.0),1.0)]
    return np.unique(np.concatenate([np.array(base,float)]+ex)),R

def psi_nodes_c(ag,bg,nmid=3001,nside=151):
    # fine grid near u=1 (source points 1 +- m/N), coarse outside
    lo=0.9; hi=1.1
    left=np.linspace(ag,lo,nside,endpoint=False) if ag<lo else np.array([ag])
    mid=np.linspace(max(ag,lo),min(bg,hi),nmid,endpoint=False) if (ag<hi and bg>lo) else np.array([])
    right=np.linspace(max(hi,ag),bg,nside) if bg>hi else np.array([bg])
    out=np.concatenate([left,mid,right])
    return np.unique(out)

def sup_c(N,c,al=None,be=0.125,ngq=3,k=8,iters=600,seed=1):
    if al is None: al=1.0/math.log(N)
    Lam=JL.sieve_Lambda(int((1+c)*N)+10); S=JL.S_sing(N)
    bn,R=b_nodes_c(N,c)
    # every integer 2..floor(R) must be a node (arithmetic atoms)
    ints=np.arange(2,int(R)+1,dtype=float)
    miss=[m for m in ints if not np.any(np.abs(bn-m)<1e-9)]
    if miss: bn=np.unique(np.concatenate([bn,np.array(miss)]))
    ag=c+5e-4; bg=2.0-c-5e-4
    un=psi_nodes_c(ag,bg)
    Mb,_=JL.build_Mb(bn,N,al,be); Mg,_=JL.build_Mg(un,N,al,be)
    C=JL.build_C(N,bn,un,Lam,S,ngq=ngq)
    lam,Qv,it=JL.joint_sup(C,Mb,Mg,k=k,iters=iters,seed=seed,tol=1e-13)
    lam=np.asarray(lam)[::-1]
    sig=math.sqrt(max(lam[0],0.0))
    return dict(N=N,c=c,ag=ag,bg=bg,Q=float(sig),Q_over_delta=float(sig/JL.delta_N(N)),
                nb=int(C.shape[0]),ng=C.shape[1],iters=int(it),s2=float(math.sqrt(max(lam[1],0))))

if __name__=="__main__":
    jobs=[(int(a.split(":")[0]),float(a.split(":")[1])) for a in sys.argv[1:]]
    out=[]
    for N,c in jobs:
        r=sup_c(N,c); out.append(r)
        print("N=%6d c=%.2f  Q=%.6f  Q/delta=%.4f  sigma2=%.4f nb=%d ng=%d it=%d"%(
            N,c,r["Q"],r["Q_over_delta"],r["s2"],r["nb"],r["ng"],r["iters"]),flush=True)
    json.dump(out,open(ROOT+"/h4/split_fem.json","a"),indent=1)
