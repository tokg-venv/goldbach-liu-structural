
import numpy as np, math, sys
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
N=30030; al=1.0/math.log(N); be=0.125; ag=0.1005; bg=1.8995
bn,R=b_nodes(N); un=psi_nodes(ag,bg,3001,151)
Mb,db=build_Mb(bn,N,al,be); Mg,dg=build_Mg(un,N,al,be)
print("nb,ng",len(bn),len(un),"dims",Mb.shape,Mg.shape)
print("Mb diag min/max",Mb[0].min(),Mb[0].max(),"Mg diag",Mg[0].min(),Mg[0].max())
C=build_C(N,bn,un,sieve_Lambda(int(1.2*N)+10),S_sing(N),ngq=3)
print("C",C.shape,C.nnz)
# check Mb SPD via chol
for name,ab in (("Mb",Mb),("Mg",Mg)):
    try: L,LT=band_L(ab); print(name,"chol ok, min diag",L[0].min())
    except Exception as e: print(name,"chol fail",e)
