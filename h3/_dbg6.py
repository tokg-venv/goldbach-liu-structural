
import numpy as np
from scipy.linalg import cholesky_banded, solve_banded
rng=np.random.default_rng(0)
n=10
d=rng.uniform(2,4,n); e=rng.uniform(-1,1,n-1)
A=np.diag(d)+np.diag(e,1)+np.diag(e,-1)
ab=np.vstack([d,np.concatenate([e,[0.0]])])
L=cholesky_banded(ab,lower=True)
print("L[1] last",L[1][-1])
x=rng.standard_normal(n)
y=solve_banded((1,0),L,x)
# try upper format A: [superdiag padded at front, diag]
LTa=np.vstack([np.concatenate([[0.0],L[1][:-1]]), L[0]])
z1=solve_banded((0,1),LTa,y)
print("resid LTa",np.max(np.abs(A@z1-x)))
