import sys, os, math
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib_k as K
import opt_l2 as OL
import final_opt as F
d = np.load("r/a/best_194_0.06.npz")
psi, xi = d['psi'], d['xi']; w = np.full(len(xi), xi[1]-xi[0])
N, alpha, beta, Xi = 194, 0.06, 0.125, float(d['Xi'])
print("lam saved:", float(d['lam']), " Xi=", Xi, " xirange", xi[0], xi[-1])
for (T, dt) in [(8.0, 0.025), (10.0, 0.02)]:
    ts = np.arange(-T, T+dt/2, dt)
    Mt, _ = OL.Mt_grid(N, alpha, beta, T, dt, xi)
    b = w*psi
    Q = np.conj(b) @ Mt @ b
    E = np.exp(2*alpha*xi)+np.exp(2*beta*xi)
    nrm = np.sum(E/w*np.abs(b)**2)
    hs = F.build_h(psi, xi, w, (alpha,beta), ts)
    QK = K.quadK(hs, (alpha,beta), ts, N)
    nrm2s = dt*sum(np.sum(np.abs(h)**2) for h in hs)
    # also midpoint reconstruction
    hm = []
    for sig in (alpha,beta):
        hm.append((np.exp(1j*np.outer(ts, xi))*np.exp(sig*xi)[None,:]) @ b/math.sqrt(2*math.pi))
    QKm = K.quadK(hm, (alpha,beta), ts, N)
    print(f"T={T} dt={dt}: Q_Mt={Q.real:+.6e} (nrm={nrm:.4f})  QK_cell={QK.real:+.6e} (|h|^2={nrm2s:.4f})  QK_mid={QKm.real:+.6e}")
