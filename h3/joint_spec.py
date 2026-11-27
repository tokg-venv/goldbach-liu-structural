
import numpy as np, math, sys, time
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
from scipy.linalg import solve_banded, cholesky_banded
from scipy.sparse.linalg import eigsh, LinearOperator
N=22054
al=1.0/math.log(N); be=0.125; ag=0.1005; bg=1.8995
Lam=sieve_Lambda(int(1.2*N)+10); S=S_sing(N)
bn,R=b_nodes(N); un=psi_nodes(ag,bg,2001,101)
Mb,_=build_Mb(bn,N,al,be); Mg,_=build_Mg(un,N,al,be)
C=build_C(N,bn,un,Lam,S,ngq=3)
Lb,LbT=band_L(Mb); Lg,LgT=band_L(Mg)
Cd=C.toarray()
Y=solve_banded((1,0),Lb,Cd); Y=solve_banded((0,1),LgT,Y.T).T
print("Y",Y.shape,"|Y|max",np.abs(Y).max())
t=time.time()
G=Y.T@(Y)
print("G formed %.1fs"%(time.time()-t))
t=time.time()
ev=eigsh(G,k=25,which='LA',return_eigenvectors=False,tol=1e-10,maxiter=5000)
ev=np.sort(ev)[::-1]
print("eigsh %.1fs"%(time.time()-t))
print("sqrt top 15:",np.sqrt(ev[:15]))
print("sqrt ratios:",(np.sqrt(ev[:15])/math.sqrt(ev[0])))
print("norms Y^TY trace",np.trace(G))
# also plain block power with k=20, print convergence
rng=np.random.default_rng(0); k=20
Q=rng.standard_normal((Y.shape[1],k)); Q,_=np.linalg.qr(Q)
for it in range(600):
    Z=G@Q; Q,_=np.linalg.qr(Z)
    if it%50==0:
        T=Q.T@(G@Q); lam=np.linalg.eigvalsh(0.5*(T+T.T))
        print("power it",it,"top",math.sqrt(lam[-1]),"2nd",math.sqrt(lam[-2]))
