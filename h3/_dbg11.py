
import numpy as np, math
exec(open('h3/joint_lib.py').read())
rng=np.random.default_rng(0)
nb,ng=300,200
def rand_tri(n,lo,hi):
    d=rng.uniform(lo,hi,n); e=rng.uniform(-1,1,n-1)*np.minimum(d[:-1],d[1:])*0.3
    ab=np.vstack([d,np.concatenate([e,[0.0]])]); return ab
Mb=rand_tri(nb,1,10); Mg=rand_tri(ng,1,10)
C=np.zeros((nb,ng)); 
for _ in range(400):
    i=rng.integers(nb); j=rng.integers(ng); C[i,j]+=rng.standard_normal()
from scipy.sparse import csr_matrix
Cs=csr_matrix(C)
lam,Q,it=joint_sup(Cs,Mb,Mg,k=6,iters=400,seed=1)
print("joint_sup lam[:3]",lam[:3],"iters",it)
# dense reference
def dense(ab,n):
    A=np.diag(ab[0])
    for i in range(n-1): A[i+1,i]=A[i,i+1]=ab[1,i]
    return A
AMb=dense(Mb,nb); AMg=dense(Mg,ng)
Lb=np.linalg.cholesky(AMb); Lg=np.linalg.cholesky(AMg)
Y=np.linalg.solve(Lb,C); Y=np.linalg.solve(Lg,Y.T).T
sv=np.linalg.svd(Y,compute_uv=False)
print("dense sv[:3]",sv[:3]**2)
