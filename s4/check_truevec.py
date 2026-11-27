
"""s4/check_truevec.py -- does the Psi-eigenvector profile equal the true M-top-eigenvector profile?"""
import sys, os, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
import numpy as np
OUT = os.path.join(ROOT,"s4","data")
def load(N):
    z=np.load(os.path.join(ROOT,"h9","data","kern_N%d_dt0.1_T10.npz"%N)); return {k:z[k] for k in z.files}
def basis(ts,alpha,beta):
    nt=len(ts); L=nt*(ts[1]-ts[0]); k=np.arange(nt)
    xi=np.where(k<=(nt-1)//2,2*np.pi*k/L,2*np.pi*(k-nt)/L)
    Ea=np.exp(alpha*xi); Eb=np.exp(beta*xi); nrm=np.sqrt(nt*(Ea**2+Eb**2)); ph=np.exp(1j*np.outer(xi,ts))
    B=np.zeros((2*nt,nt),dtype=complex); B[:nt,:]=(ph*Ea[:,None]).T/nrm[None,:]; B[nt:,:]=(ph*Eb[:,None]).T/nrm[None,:]
    return B,xi
def gauss(x,r,s):
    w=np.exp(-0.5*((x[None,:]-x[:,None])/s)**2); w/=w.sum(1,keepdims=True); return w@r
def env(r, xi):
    y=-xi; o=np.argsort(y); y=y[o]; r=r[o]; m=y>0; y=y[m]; r=r[m]; r=r/r.sum()
    e=gauss(y,r,1.5); return y-math.log(1.0), e/e.sum()
for N in [2986, 30030]:
    d=load(N); ts=d['ts']; dt=0.1; B,xi=basis(ts,float(d['alpha']),float(d['beta']))
    M=dt*d['E']/d['den']; Mh=0.5*(M+M.conj().T)
    wM,VM=np.linalg.eigh(Mh); it=int(np.argmax(np.abs(wM))); x=VM[:,it]
    c=B.conj().T@x; r_true=np.abs(c)**2; r_true/=r_true.sum()
    e=np.load(os.path.join(OUT,"eig_N%d.npz"%N)); v1=e['v1']; r_psi=np.abs(v1)**2; r_psi/=r_psi.sum()
    y1,e1=env(r_true,xi); y2,e2=env(r_psi,xi)
    # align: both are y (=-xi) with y>0; same grid, so TV direct
    mm=np.abs(y1-y2)<1e-9
    d_tv=float(0.5*np.sum(np.abs(e1-e2))*(y1[1]-y1[0])) if mm.all() else float('nan')
    lam_true=float(wM[it]); lam_psi=float(e['lam'][0])
    # also: how much of x is in range(B)
    res=float(np.linalg.norm(x-B@c)/np.linalg.norm(x))
    print("N=%5d lam(M)=%.6f lam(Psi)=%.6f rel=%.1e ; ||x-BB^Hx||/||x||=%.2e ; TV(true-envelope, Psi-envelope)=%.4f"%(
        N, lam_true, abs(lam_psi), abs(lam_true-lam_psi)/lam_true, res, d_tv))
