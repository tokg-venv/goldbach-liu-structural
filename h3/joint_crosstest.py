
import numpy as np, math, sys, time
sys.path.insert(0,'.')
exec(open('h3/joint_lib.py').read())
def build(N,nmid=2001,nside=101,ngq=3):
    al=1.0/math.log(N); be=0.125; ag=0.1005; bg=1.8995
    Lam=sieve_Lambda(int(1.2*N)+10); S=S_sing(N)
    bn,R=b_nodes(N); un=psi_nodes(ag,bg,nmid,nside)
    Mb,_=build_Mb(bn,N,al,be); Mg,_=build_Mg(un,N,al,be)
    C=build_C(N,bn,un,Lam,S,ngq=ngq)
    return C,Mb,Mg,bn,un
for N in [2986,4006]:
    C,Mb,Mg,bn,un=build(N)
    print("N",N,"shape",C.shape,"nb",len(bn)-2,"ng",len(un)-2)
    lam,Q,it=joint_sup(C,Mb,Mg,k=6,iters=2000,seed=1,tol=1e-13)
    print("  subspace:",math.sqrt(lam[-1]),"iters",it)
    # dense generalized: A=C^T Mb^{-1} C ; solve A d = mu Mg d
    Cd=C.toarray()
    Mbd=np.zeros((C.shape[0],C.shape[0])); Mbd[np.arange(C.shape[0]),np.arange(C.shape[0])]=Mb[0]
    for i in range(C.shape[0]-1): Mbd[i+1,i]=Mbd[i,i+1]=Mb[1,i]
    Y=np.linalg.solve(np.linalg.cholesky(Mbd),Cd)
    Mgd=np.zeros((C.shape[1],C.shape[1])); Mgd[np.arange(C.shape[1]),np.arange(C.shape[1])]=Mg[0]
    for i in range(C.shape[1]-1): Mgd[i+1,i]=Mgd[i,i+1]=Mg[1,i]
    Y=np.linalg.solve(np.linalg.cholesky(Mgd),Y.T).T
    sv=np.linalg.svd(Y,compute_uv=False)
    print("  dense s1=%.6f  s2=%.6f  ratio=%.3f"%(sv[0],sv[1],sv[1]/sv[0]))
