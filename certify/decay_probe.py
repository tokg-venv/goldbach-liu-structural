import sys, os, math
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, os.path.join(ROOT,"certify"))
import riesz_f as RF
N=194; alpha=0.06; beta=0.125
F = RF.FFun(N,3.,10.); G = RF.GFun()
print("tau supp f:", F.supp_tau(N), " g:", G.supp_tau(N))
for T in (0,5,10,20,40,80):
    s = np.array([alpha+1j*T, beta+1j*T])
    print("t=%5.1f |v_f|=%.3e %.3e  |v_g|=%.3e %.3e" % (T, abs(RF.v_fun(F,s,N,alpha,beta)[0]), abs(RF.v_fun(F,s,N,alpha,beta)[1]),
                                                          abs(RF.v_fun(G,s,N,alpha,beta)[0]), abs(RF.v_fun(G,s,N,alpha,beta)[1])))
# grid-norm truncation of ||v_f||^2, ||v_g||^2
for T in (20,40,80,160):
    t = np.linspace(-T,T,4001); s=np.concatenate([alpha+1j*t, beta+1j*t]); dt=t[1]-t[0]
    nf = dt*np.sum(np.abs(RF.v_fun(F,s,N,alpha,beta))**2); ng = dt*np.sum(np.abs(RF.v_fun(G,s,N,alpha,beta))**2)
    print("T=%5.1f grid norms: ||vf||^2=%.6f (formula %.6f)  ||vg||^2=%.6f (formula %.6f)" % (T,nf,RF.norm_formula(F,N,alpha,beta),ng,RF.norm_formula(G,N,alpha,beta)))