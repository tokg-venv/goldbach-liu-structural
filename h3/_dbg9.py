
import numpy as np, math, sys
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
from scipy.sparse import coo_matrix
from certify.riesz_f import FFun, bump_b, norm_formula
N=30030; al=1.0/math.log(N); be=0.125; ag=0.1005; bg=1.8995; M=N/20.0
Lam=sieve_Lambda(int(1.2*N)+10); S=S_sing(N)
bn,R=b_nodes(N); un=psi_nodes(ag,bg,3001,151)
Mb,db=build_Mb(bn,N,al,be); Mg,dg=build_Mg(un,N,al,be)
ng=len(un)-2
# single point functional at u=1: build C_single shape (1,ng)
dofg=dof_map(un)
rows=[];cols=[];vals=[]
for j,w in pweights(un,dofg,1.0): rows.append(0);cols.append(j);vals.append(w)
Cs=coo_matrix((vals,(rows,cols)),shape=(1,ng)).tocsr()
g=Cs.T.toarray()[:,0]
sup=math.sqrt(float(g@band_solve(Mg,g)))
print("FEM sup |psi(1)|/||psi|| =",sup)
# exact Green K(1,1)
def _A(u): return -(N**(-2*al)*u**(-2-2*al)/(2+2*al)+N**(-2*be)*u**(-2-2*be)/(2+2*be))
Aag=_A(ag); Htot=_A(bg)-Aag
def H(u): return _A(u)-Aag
K11=H(1.0)*(Htot-H(1.0))/Htot
print("exact sqrt(2pi K(1,1)) =",math.sqrt(2*math.pi*K11),"K11=",K11)
# arithmetic sources via h2/d style
ms=np.arange(2,int(R))
keep=(np.gcd(ms,N)==1)
ms=ms[keep]
bs=bump_b(ms.astype(float),M,2*M)
lam=Lam[ms]; dp=Lam[N+ms]; dm=Lam[N-ms]
u1=1.0+ms/N; u2=1.0-ms/N
P=np.concatenate([u1,u2]); C=np.concatenate([lam*bs*dp/N,-lam*bs*dm/N])
nz=C!=0; P=P[nz];C=C[nz]
aa=C*np.sqrt(P)
U=P[:,None];V=P[None,:]
Hmin=H(np.minimum(U,V));Hmax=H(np.maximum(U,V));K=Hmin*(Htot-Hmax)/Htot
sup_arith=math.sqrt(2*math.pi*float(aa@K@aa))
nf=math.sqrt(norm_formula(FFun(N,M,2*M),N,al,be))
print("exact sup|arith| =",sup_arith," Q_arith=",sup_arith/nf, "  [h2/d uncon wide 0.0203]")
# FEM arithmetic-only sup
C_ar=build_C(N,bn,un,Lam,S,ngq=3,arith_only=True)
coef=bump_b(bn,M,2*M)[1:-1]
g=C_ar.T@coef
print("FEM sup|arith| =",math.sqrt(2*math.pi*float(g@band_solve(Mg,g))))
