
import numpy as np, math
rng=np.random.default_rng(0)
nb,ng=300,200
def rand_tri(n,lo,hi):
    d=rng.uniform(lo,hi,n); e=rng.uniform(-1,1,n-1)*np.minimum(d[:-1],d[1:])*0.3
    return np.diag(d)+np.diag(e,1)+np.diag(e,-1),d,e
AMb,db,eb=rand_tri(nb,1,10); AMg,dg,eg=rand_tri(ng,1,10)
C=np.zeros((nb,ng))
for _ in range(400):
    i=rng.integers(nb); j=rng.integers(ng); C[i,j]+=rng.standard_normal()
Lb=np.linalg.cholesky(AMb); Lg=np.linalg.cholesky(AMg)
Y=np.linalg.solve(Lb,C); Y=np.linalg.solve(Lg,Y.T).T
sv=np.linalg.svd(Y,compute_uv=False); print("dense sv2",sv[:3]**2)
T=np.linalg.solve(AMg,C.T@np.linalg.solve(AMb,C))
ev=np.linalg.eigvalsh(0.5*(T+T.T)); print("eig T",ev[-3:])
# power iteration as implemented
def Mg_inv(x):
    return np.linalg.solve(AMg,x)
def Mb_inv(x): return np.linalg.solve(AMb,x)
k=6
Q=rng.standard_normal((ng,k))
Bm=Q.T@Mg_inv(Q); Lc=np.linalg.cholesky(0.5*(Bm+Bm.T)); Q=np.linalg.solve(Lc.T,Q)  # WRONG? test both
for variant in ["solve(Lc.T,Q)","solve(Lc,Q.T).T"]:
    Q=rng.standard_normal((ng,k)); Bm=Q.T@Mg_inv(Q); Lc=np.linalg.cholesky(0.5*(Bm+Bm.T))
    Q=np.linalg.solve(Lc.T,Q) if variant=="solve(Lc.T,Q)" else np.linalg.solve(Lc,Q.T).T
    print(variant,"orth err",np.max(np.abs(Q.T@AMg@Q-np.eye(k))))
