
import numpy as np, math, sys
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
N=30030; al=1.0/math.log(N); be=0.125; ag=0.1005; bg=1.8995
Lam=sieve_Lambda(int(1.2*N)+10); S=S_sing(N)
bn,R=b_nodes(N); un=psi_nodes(ag,bg,3001,151)
Mb,db=build_Mb(bn,N,al,be); Mg,dg=build_Mg(un,N,al,be)
from scipy.sparse import coo_matrix
# pick one atom m=1500 (gcd(1500,30030)? 30030=2*3*5*7*11*13; 1500 shares 2,3,5 -> gcd!=1)
for m in [1499, 1501, 2, 3, 5, 7, 11, 17]:
    if math.gcd(m,N)!=1: continue
    lm=Lam[m]; dp=Lam[N+m]; dm=Lam[N-m]
    print("m",m,"lam",lm,"dp",dp,"dm",dm)
    # FEM functional
    dofg=dof_map(un); rows=[];cols=[];vals=[]
    for p,gam in ((1+m/N, lm*dp*math.sqrt(1+m/N)/N),(1-m/N,-lm*dm*math.sqrt(1-m/N)/N)):
        if gam==0: continue
        for j,w in pweights(un,dofg,p): rows.append(0);cols.append(j);vals.append(gam*w)
    Cs=coo_matrix((vals,(rows,cols)),shape=(1,len(un)-2)).tocsr()
    g=Cs.T.toarray()[:,0]
    suph=math.sqrt(2*math.pi*float(g@band_solve(Mg,g)))
    # exact
    def _A(u): return -(N**(-2*al)*u**(-2-2*al)/(2+2*al)+N**(-2*be)*u**(-2-2*be)/(2+2*be))
    Aag=_A(ag); Htot=_A(bg)-Aag
    def H(u): return _A(u)-Aag
    def K(u,v):
        return H(min(u,v))*(Htot-H(max(u,v)))/Htot
    a1=lm*dp*math.sqrt(1+m/N)/N; a2=-lm*dm*math.sqrt(1-m/N)/N
    v=2*math.pi*(a1*a1*K(1+m/N,1+m/N)+2*a1*a2*K(1+m/N,1-m/N)+a2*a2*K(1-m/N,1-m/N))
    print("   FEM sup",suph," exact sup",math.sqrt(max(v,0)), " ratio", suph/math.sqrt(max(v,1e-300)))
