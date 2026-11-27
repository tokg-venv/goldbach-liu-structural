
import numpy as np
from scipy.linalg import cholesky_banded, solve_banded
rng=np.random.default_rng(0)
n=10
d=rng.uniform(2,4,n); e=rng.uniform(-1,1,n-1)
A=np.diag(d)+np.diag(e,1)+np.diag(e,-1)
ab=np.vstack([d,e])   # lower: ab[0]=diag, ab[1]=subdiag
L=cholesky_banded(ab,lower=True)
LT=np.vstack([np.concatenate([[0.0],L[1][:-1]]), L[0]])
x=rng.standard_normal(n)
y=solve_banded((1,0),L,x)
z=solve_banded((0,1),LT,y)
print("z",z)
print("dense",np.linalg.solve(A,x))
print("resid",np.max(np.abs(A@z-x)))
# check L L^T
LL=np.diag(L[0])+np.diag(L[1][:-1],-1)
print("LLT err",np.max(np.abs(LL@LL.T-A)))
