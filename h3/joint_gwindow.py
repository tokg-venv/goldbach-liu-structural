
import numpy as np, math, sys, json
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
def make_bn(N):
    base=b_nodes(N)[0]
    ex=[np.arange(0.5,100.0,1.0), np.array([0.15,0.25,0.45,0.6,0.85,0.9,0.95]),
        np.arange(1.25,20.0,1.0), np.arange(100.5,200.0,1.0)]
    return np.unique(np.concatenate([base]+ex))
out={}
for N in [2986,4006,10006,14002,22054,30030,40026,60060]:
    al=1.0/math.log(N); be=0.125
    Lam=sieve_Lambda(int(1.2*N)+10); S=S_sing(N)
    bn=make_bn(N)
    row={"N":N,"delta":delta_N(N)}
    for tag,(ag,bg) in [("hex_0.8_1.2",(0.8,1.2)),("wide_0.1005_1.8995",(0.1005,1.8995)),("mid_0.4_1.6",(0.4,1.6))]:
        if tag.startswith("hex"):
            un=np.linspace(ag,bg,4001)
        else:
            un=psi_nodes(ag,bg,3001,151)
        Mb,_=build_Mb(bn,N,al,be); Mg,_=build_Mg(un,N,al,be)
        C=build_C(N,bn,un,Lam,S,ngq=3)
        lam,Qv,it=joint_sup(C,Mb,Mg,k=8,iters=800,seed=1,tol=1e-13)
        sig=math.sqrt(max(lam[-1],0))
        row[tag]=dict(Q=sig,Q_over_delta=sig/delta_N(N))
    out[str(N)]=row
    print("N=%6d delta=%.4f | hex(0.8,1.2): Q=%.5f Q/d=%.4f | mid(0.4,1.6): Q=%.5f Q/d=%.4f | wide: Q=%.5f Q/d=%.4f"%(
        N,row['delta'],row['hex_0.8_1.2']['Q'],row['hex_0.8_1.2']['Q_over_delta'],
        row['mid_0.4_1.6']['Q'],row['mid_0.4_1.6']['Q_over_delta'],
        row['wide_0.1005_1.8995']['Q'],row['wide_0.1005_1.8995']['Q_over_delta']),flush=True)
json.dump(out,open('h3/joint_gwindow.json','w'),indent=1)
