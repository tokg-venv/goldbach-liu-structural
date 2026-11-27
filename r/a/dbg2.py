import sys, os, math
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib_k as K
import final_opt as F
ROOT = K.ROOT
sys.path.insert(0, os.path.join(ROOT, 'audit', 'b'))
import audit_lib as AL
d = np.load("r/a/best_194_0.06.npz")
psi, xi = d['psi'], d['xi']; w = np.full(len(xi), xi[1]-xi[0])
print("psi max", np.abs(psi).max(), "mean", np.mean(np.abs(psi)))
T, dt = 10.0, 0.02
ts = np.arange(-T, T+dt/2, dt)
hs = F.build_h(psi, xi, w, (0.06,0.125), ts)
for a,h in enumerate(hs):
    print(f"line{a} max|h|={np.abs(h).max():.4e} h(t=0)={h[0]:.3e} |h| at t=0,1,2,4,6,8:",
          ["%.2e"%abs(h[np.argmin(abs(ts-t))]) for t in (0,1,2,4,6,8)])
    print("   ||h||^2 =", dt*np.sum(np.abs(h)**2))
s_all = np.concatenate([0.06+1j*ts, 0.125+1j*ts]); h_all = np.concatenate(hs)
CHI,_ = AL.chars()
g = AL.g_imprim_grid(s_all, CHI)
print("g max", np.abs(g).max(), "argmax t", ts[np.unravel_index(np.argmax(abs(g)), g.shape)[0] % len(ts)])
A = (np.conj(h_all)/(1+s_all)) @ g
print("|A|: max %.3e mean %.3e" % (np.abs(A).max(), np.abs(A).mean()))
print("P =", 2.0/96*np.sum(np.abs(A)**2))
# termwise bound
print("dt*sum|h||g|/|1+s| =", dt*np.sum(np.abs(h_all)*np.abs(g).max()/np.abs(1+s_all)))
print("contrib per chi worst:", np.max(np.abs((np.conj(h_all)/(1+s_all)) * g[:,0])*dt))
