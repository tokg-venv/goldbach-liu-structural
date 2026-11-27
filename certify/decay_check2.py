import sys, os, math
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, os.path.join(ROOT,"certify"))
import riesz_f as RF
N=194; alpha=0.06; beta=0.125
G = RF.GFun()
tmin,tmax = G.supp_tau(N)
# fine trapezoid
tau = np.linspace(tmin, tmax, 200001); h=tau[1]-tau[0]
psi = RF.psi_v(G,tau,N,alpha,beta)
print("psi: min %.3f max %.3f  |psi| max %.3f" % (psi.min(), psi.max(), np.abs(psi).max()))
print("tau endpoints:", tmin, tmax, " psi at ends:", psi[0], psi[-1])
for t in (20,40,80,160):
    s = np.array([beta+1j*t])
    vgl = RF.v_fun(G,s,N,alpha,beta,ngl=800)[0]
    vtrap = h*np.sum(psi*np.exp(s[0]*tau))/math.sqrt(2*math.pi)
    print("t=%4d  GL800=%+.6e  trap=%+.6e" % (t, vgl, vtrap))
# probe where psi has jumps: derivative magnitudes
dpsi = np.gradient(psi, h)
print("max|psi'| = %.3e at tau=%.4f ; psi range" % (np.abs(dpsi).max(), tau[np.argmax(np.abs(dpsi))]))
# print psi at a coarse grid
for k in range(0, len(tau), 12000):
    print("  tau=%.4f psi=%+.4f" % (tau[k], psi[k]))