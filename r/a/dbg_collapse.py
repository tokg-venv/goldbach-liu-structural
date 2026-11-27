import sys, os, math
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib_k as K
ROOT = K.ROOT
sys.path.insert(0, os.path.join(ROOT, 'audit', 'b'))
import audit_lib as AL

d = np.load(os.path.join(os.path.dirname(os.path.abspath(__file__)), "opt_l2_best.npz"))
xi, psi = d['xi'], d['psi']; N, alpha, beta, Xi = int(d['N']), float(d['alpha']), float(d['beta']), float(d['Xi'])
nxi = len(xi); q, wq = np.polynomial.legendre.leggauss(nxi); w = wq * Xi
T, dt = 8.0, 0.025
ts = np.arange(-T, T+dt/2, dt)
print("psi: max|psi|=%.4f  min/max xi=%.4f %.4f  |psi|^2*w sum=%.5f" % (np.abs(psi).max(), xi[0], xi[-1], np.sum(np.abs(psi)**2*w)))
print("edge psi values:", psi[:4], psi[-4:])
sigs = (alpha, beta)
hs = []
for sig in sigs:
    s = sig + 1j*ts
    E = np.exp(1j*np.outer(ts, xi))*np.exp(sig*xi)[None,:]
    S = 2.0*np.sinh(0.5*np.outer(s, w))/s[:,None]
    hs.append(((E*S) @ psi)/math.sqrt(2*math.pi))
for a,h in enumerate(hs):
    print(f"line {a}: max|h|={np.abs(h).max():.3e}  ||h||^2={np.sum(np.abs(h)**2)*dt:.6f}  h[0]={h[0]:.4f}")
nrm = dt*sum(np.sum(np.abs(h)**2) for h in hs)
print("||h||^2 sampled =", nrm, " Plancherel =", np.sum(w*(np.exp(2*alpha*xi)+np.exp(2*beta*xi))*np.abs(psi)**2))
s_all = np.concatenate([sigs[0]+1j*ts, sigs[1]+1j*ts]); h_all = np.concatenate(hs)
CHI,_ = AL.chars()
g = AL.g_imprim_grid(s_all, CHI)
print("g shape", g.shape, "max|g|", np.abs(g).max(), "median", np.median(np.abs(g)))
A = (np.conj(h_all)/(1+s_all)) @ g
print("|A| max", np.abs(A).max(), "P=", 2.0/(96-1+1)*0+2.0/96*np.sum(np.abs(A)**2) if False else 2.0/96*np.sum(np.abs(A)**2))
# check a few g values against audit/a implementation
sys.path.insert(0, os.path.join(ROOT, 'audit', 'a'))
import g_imprim as GI
idx = [0, 100, len(s_all)//2, len(s_all)-1]
g2 = GI.g_imprim_grid(s_all[idx], 97, CHI)
print("cross-check g: audit_b vs audit_a rel diff:", np.abs(g[idx,:]-g2.T).max()/np.abs(g2).max())
