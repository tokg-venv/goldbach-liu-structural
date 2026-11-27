
import numpy as np, ll_core as L, ll_kernel as K
p=97; N=194; alpha=0.06; beta=0.125; T=3.0; dt=0.05
r1 = L.normP(p, alpha, beta, T=T, dt=dt)
r2 = K.kernel_matrix(N, alpha=alpha, beta=beta, T=T, dt=dt)
print("gram_P normP =", round(r1["normP"],4), " trP=",round(r1["trP"],4))
print("kernel  normP =", round(r2["normP"],4), " ||T||=",round(r2["norm"],4))
# compare the two matrices directly
ts = np.arange(-T, T+1e-9, dt)
A = L.gram_P(p, ts, (alpha, beta))          # includes 1/(1+s)
G = (A*dt) @ A.conj().T
phi=p-1
Mref = (2.0/phi)*G
pts = np.concatenate([alpha+1j*ts, beta+1j*ts])
CHI, js = L.char_table(p)
Araw = np.zeros((len(js), len(pts)), dtype=complex)
for i,s in enumerate(pts): Araw[:,i] = L.g_chi(s,p,CHI)
Pmat = (2.0/phi)*(Araw.T @ Araw.conj())
den = (1+pts)[:,None]*(1+np.conj(pts))[None,:]
w = np.full(len(pts), dt)
M2 = np.sqrt(np.outer(w,w))*Pmat/den
print("max |Mref-M2|/|Mref| =", np.max(np.abs(Mref-M2))/np.max(np.abs(Mref)))
print("eig ref:", np.linalg.eigvalsh(Mref)[-3:])
print("eig m2 :", np.linalg.eigvalsh(M2)[-3:])
