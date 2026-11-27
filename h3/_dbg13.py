
import numpy as np
rng=np.random.default_rng(0)
nb,ng=300,200
def rand_tri(n,lo,hi):
    d=rng.uniform(lo,hi,n); e=rng.uniform(-1,1,n-1)*np.minimum(d[:-1],d[1:])*0.3
    return np.diag(d)+np.diag(e,1)+np.diag(e,-1)
AMb=rand_tri(nb,1,10); AMg=rand_tri(ng,1,10)
C=np.zeros((nb,ng))
for _ in range(400):
    i=rng.integers(nb); j=rng.integers(ng); C[i,j]+=rng.standard_normal()
A=C.T@np.linalg.solve(AMb,C)   # ng x ng symmetric PSD
Lg=np.linalg.cholesky(AMg)
# whiten: sigma2 = eig of  Lg^{-1} A Lg^{-T}
Wm=np.linalg.solve(Lg,A); Wm=np.linalg.solve(Lg,Wm.T).T
ev=np.linalg.eigvalsh(0.5*(Wm+Wm.T)); print("true sigma2 top",ev[-3:])
# my iteration with dense inverses
def Mg_inv(x): return np.linalg.solve(AMg,x)
k=6
Q=rng.standard_normal((ng,k))
Bm=Q.T@Mg_inv(Q); Lc=np.linalg.cholesky(0.5*(Bm+Bm.T)); Q=np.linalg.solve(Lc,Q.T).T
for it in range(300):
    Z0=A@Q; Y=Mg_inv(Z0)
    Bm=Z0.T@Y; Lc=np.linalg.cholesky(0.5*(Bm+Bm.T)); Qn=np.linalg.solve(Lc,Y.T).T
    Zn=A@Qn; T=Qn.T@Zn; lam=np.linalg.eigvalsh(0.5*(T+T.T))
    if it%50==0: print(it,lam[-3:])
    Q=Qn
print("final",lam)
print("orth err",np.max(np.abs(Q.T@AMg@Q-np.eye(k))))
