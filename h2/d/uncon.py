import numpy as np, math, sys
sys.path.insert(0,'.')
exec(open('h2/d/opt_g.py').read().split("if __name__=='__main__'")[0])
res={}
for N in [22054,30030]:
    alpha=1.0/math.log(N); M=N/20.0
    Lam,_=sieve_Lambda(int(1.2*N)+10)
    for tag,(a,b) in {'restricted':(0.8,1.2),'wide':(0.1005,1.8995)}.items():
        P,C,dat = arithmetic_sources(N, M, Lam)
        G = Green1D(N, alpha, 0.125, a, b)
        aa=C*np.sqrt(P); Kaa=G.K(P,P)
        qunc = math.sqrt(2*math.pi*float(aa@Kaa@aa))
        nf = math.sqrt(norm_formula(FFun(N,M,2*M),N,alpha,0.125))
        qw = q_opt(N,M,alpha,0.125,a,b,Lam)
        res[f'{N}_{tag}']=dict(Q_unconstrained=qunc/nf, Q_constrained=qw['Q'], nf=nf)
        print(f"N={N} {tag}: Q_unconstrained={qunc/nf:.5f}  Q_constrained(J=0)={qw['Q']:.5f}  nf={nf:.4f}")
import json; json.dump(res, open('h2/d/unconstrained.json','w'), indent=1)
