
import numpy as np, math, sys
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read().split("if __name__=='__main__'")[0])
N=30030; al=1.0/math.log(N); be=0.125; ag=0.1005; bg=1.8995
un=psi_nodes(ag,bg,nmid=3001,nside=151)
print("ng",len(un),"min diff",np.min(np.diff(un)),"dups",np.sum(np.diff(un)==0))
ab=build_Mg(un,N,al,be)
print("ab[0] min/max",ab[0].min(),ab[0].max())
print("ab[1] min/max",ab[1].min(),ab[1].max())
# build dense for small subset
n=len(un); A=np.diag(ab[0]); 
for i in range(n-1): A[i+1,i]=A[i,i+1]=ab[1,i]
print("n",n,"eigs",np.linalg.eigvalsh(A)[:3],np.linalg.eigvalsh(A)[-3:])
from scipy.linalg import cholesky_banded
try:
    L=cholesky_banded(ab,lower=True); print("chol ok",L[0].min())
except Exception as e: print("chol fail",e)
