
import numpy as np, math, sys
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
N=30030; al=1.0/math.log(N); be=0.125; ag=0.1005; bg=1.8995
bn,R=b_nodes(N); un=psi_nodes(ag,bg,3001,151)
Mb,db=build_Mb(bn,N,al,be); Mg,dg=build_Mg(un,N,al,be)
print(Mg.shape)
from scipy.linalg import cholesky_banded, solve_banded
L=cholesky_banded(Mg,lower=True)
print("L diag",L[0].min(),L[0].max(),"sub",L[1].min(),L[1].max(),"nan",np.isnan(L).sum())
x=np.ones(Mg.shape[1])
try:
    y=solve_banded((1,0),L,x); print("lower solve ok")
except Exception as e: print("lower solve fail",e)
LT=np.vstack([L[0],np.concatenate([L[1][:-1],[0.0]])])
try:
    z=solve_banded((0,1),LT,y); print("upper solve ok",z[:3])
except Exception as e: print("upper solve fail",e)
# direct dense check
n=Mg.shape[1]; A=np.diag(Mg[0])
for i in range(n-1): A[i+1,i]=A[i,i+1]=Mg[1,i]
print("eig min",np.linalg.eigvalsh(A)[:2])
