import sys, os, math
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, ROOT+"/h2/c", ROOT+"/sprint/C", ROOT+"/s/c", ROOT+"/r/n"]: sys.path.insert(0,d)
import numpy as np
exec(open(ROOT+"/h4/eig_diag.py").read().split('def analyse')[0])
M,ts,alpha,beta=build_T(30030,0.1,10.0)
nt=len(ts); print("nt",nt,"M",M.shape,"herm",np.abs(M-M.conj().T).max(),"imag",np.abs(M.imag).max())
ev,V=np.linalg.eigh(M); i=int(np.argmax(np.abs(ev))); x=V[:,i]
print("eig",ev[i],"|x|",np.linalg.norm(x),"imag x",np.abs(x.imag).max())
ha=x[:nt]; hb=x[nt:]
print("row norms", np.linalg.norm(ha), np.linalg.norm(hb))
tau=2*np.pi*np.fft.fftfreq(nt,0.1)
Fa=np.fft.fft(ha); Fb=np.fft.fft(hb)
Pa=(0.1/np.sqrt(2*np.pi))*np.exp(-alpha*tau)*Fa; Pb=(0.1/np.sqrt(2*np.pi))*np.exp(-beta*tau)*Fb
print("psi consist", np.linalg.norm(Pa-Pb)/np.linalg.norm(Pa))
e=(np.abs(Pa)**2)*np.exp(2*alpha*tau)
print("energy frac by tau sign (raw FFT):", e[tau<0].sum()/e.sum())
# check projection matrix
n=nt; k=np.arange(n); D=np.exp(-2j*np.pi*np.outer(k,k)/n)
mask=(tau<2.30)
Pr=(D.conj().T@np.diag(mask.astype(complex))@D)/n
print("Pr herm",np.abs(Pr-Pr.conj().T).max(),"Pr^2-Pr",np.abs(Pr@Pr-Pr).max(),"rank",np.linalg.matrix_rank(Pr))
xL=np.zeros_like(x); xL[:nt]=Pr.real@ha; xL[nt:]=Pr.real@hb
print("eta", np.linalg.norm(xL)**2/np.linalg.norm(x)**2)
# alternative: direct filtering in psi picture then invert: psi_masked -> h
print("psi-based eta:", (np.abs(Pa)**2*np.exp(2*alpha*tau))[tau<2.30].sum()/ (np.abs(Pa)**2*np.exp(2*alpha*tau)).sum())
print("tau range", tau.min(), tau.max(), "n neg", (tau<0).sum())
