
"""h9/validate_freqkernel.py -- validate the frequency-space kernel machinery on synthetic kernels."""
import sys, os, math, numpy as np
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"; sys.path.insert(0,ROOT)
def basis(ts,alpha,beta):
    nt=len(ts); L=nt*(ts[1]-ts[0]); k=np.arange(nt)
    xi=np.where(k<=(nt-1)//2,2*np.pi*k/L,2*np.pi*(k-nt)/L)
    Ea=np.exp(alpha*xi); Eb=np.exp(beta*xi); ph=np.exp(1j*np.outer(xi,ts))
    nrm=np.sqrt((np.abs(ph)**2).sum(1)*(Ea**2+Eb**2))
    B=np.zeros((2*nt,nt),dtype=complex)
    B[:nt,:]=(ph*Ea[:,None]).T/nrm[None,:]; B[nt:,:]=(ph*Eb[:,None]).T/nrm[None,:]
    return B,xi
ts=np.arange(-10,10.05,0.1); nt=len(ts); alpha=0.125; beta=0.125
B,xi=basis(ts,alpha,beta); dxi=xi[1]-xi[0]
def stats(Psi,tag):
    nt=len(xi); A=np.abs(Psi)**2; tot=A.sum()
    diag=np.diag(Psi); 
    # anti-diagonal map
    anti=np.zeros_like(Psi)
    for k in range(nt):
        kp=int(np.argmin(np.abs(xi+xi[k])))
        if abs(xi[kp]+xi[k])<1e-9: anti[kp,k]=Psi[kp,k]
    K=np.abs(np.arange(nt)[None,:]-np.arange(nt)[:,None])
    def b95(P):
        for m in [0,1,2,4,8,16,32,64,100]:
            if np.linalg.norm(P*(K<=m),2)>=0.95*np.linalg.norm(P,2): return m
        return None
    print("%-28s ||Psi||2=%9.4f  Fdiag=%.3f Fanti=%.3f  max|diag|=%.4f  b95=%s"%(tag,np.linalg.norm(Psi,2),
        (np.abs(diag)**2).sum()/tot,(np.abs(anti)**2).sum()/tot,np.abs(diag).max(),b95(Psi)))
    return Psi
# 1. pure Toeplitz kernel f(t_i-t_j)
def toepl(Kfun):
    return np.array([[Kfun(ts[i]-ts[j]) for j in range(nt)] for i in range(nt)],dtype=complex)
def hank(Kfun):
    return np.array([[Kfun(ts[i]+ts[j]) for j in range(nt)] for i in range(nt)],dtype=complex)
def embed(A):
    M=np.zeros((2*nt,2*nt),dtype=complex); M[:nt,:nt]=A; M[nt:,nt:]=A; return M
for nm,fn in [("f smooth (gauss, width1)",lambda u: np.exp(-u*u)),
              ("f rough (e^{i*3u}, Dirichlet)",lambda u: np.exp(3j*u)),
              ("f real cos(5u)",lambda u: np.cos(5*u))]:
    M=embed(toepl(fn)); Psi=stats(B.conj().T@M@B,"Toeplitz "+nm)
    M=embed(hank(fn)); Psi=stats(B.conj().T@M@B,"Hankel   "+nm)
# rank-one kernel
u=np.exp(-(ts/2.)**2)*np.exp(7j*ts); v=np.exp(-(ts/3.)**2)*np.exp(-2j*ts)
M=embed(np.outer(u,np.conj(v))); stats(B.conj().T@M@B,"rank-one u(t)conj(v(t'))")
# 2x2 line block structure with different Toeplitz symbols
M=np.zeros((2*nt,2*nt),dtype=complex); t2=toepl(lambda x: np.exp(-x*x)); t3=toepl(lambda x: np.exp(-(x/2)**2))
M[:nt,:nt]=t2; M[nt:,nt:]=t3; M[:nt,nt:]=0.3*t2; M[nt:,:nt]=0.3*t3
stats(B.conj().T@M@B,"2-line Toeplitz blocks")
