
import numpy as np, math, sys
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
from certify.riesz_f import FFun, bump_b, norm_formula
N=30030; al=1.0/math.log(N); be=0.125; ag=0.1005; bg=1.8995; M=N/20.0
Lam=sieve_Lambda(int(1.2*N)+10); S=S_sing(N)
bn,R=b_nodes(N); un=psi_nodes(ag,bg,3001,151)
Mb,db=build_Mb(bn,N,al,be); Mg,dg=build_Mg(un,N,al,be)
coef=bump_b(bn,M,2*M)[1:-1]; nf=math.sqrt(float(coef@band_mv(Mb,coef)))
print("nf=",nf)
for tag,kw in (("arith_only",dict(arith_only=True)),("model_only",dict(model_only=True)),("full",dict())):
    C=build_C(N,bn,un,Lam,S,ngq=3,**kw)
    g=C.T@coef
    sup=math.sqrt(2*math.pi*float(g@band_solve(Mg,g)))
    print(tag,"sup|B|/||psi||=",sup,"  Q=sup/nf=",sup/nf)
# J value for the bump
J=-S/N*0
Cmodel=build_C(N,bn,un,Lam,S,ngq=3,model_only=True)
gJ=Cmodel.T@coef
print("nnz model",Cmodel.nnz)
