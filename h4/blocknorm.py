import sys, os, math, json
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, ROOT+"/h2/c", ROOT+"/sprint/C", ROOT+"/s/c", ROOT+"/r/n"]: sys.path.insert(0,d)
import numpy as np
exec(open(ROOT+"/h4/eig_diag.py").read().split('if __name__')[0])

for N,refQ in [(30030,0.14793),(22054,0.10617),(14002,0.17839)]:
    M,ts,alpha,beta=build_T(N,0.1,10.0); nt=len(ts)
    ev=np.linalg.eigvalsh(M); normT=float(np.abs(ev).max())
    delta=math.sqrt(LC.S_ser(N)/N)*math.log(N)**1.5
    print("=== N=%d  ||T||=%.6f  delta=%.6f  h3 Q=%.5f (Q/T=%.3f) ==="%(N,normT,delta,refQ,refQ/normT))
    for c in (0.02,0.05,0.1,0.2,0.3,0.5):
        tc=-math.log(c*N)
        Pr,_=band_proj(nt,0.1,tc)
        # full projector on 2-row space
        P=np.zeros((2*nt,2*nt),complex); P[:nt,:nt]=Pr; P[nt:,nt:]=Pr
        L=P; F=np.eye(2*nt)-P
        D=F@M@L        # operator  F <- L
        sv=np.linalg.svd(D,compute_uv=False)
        print("  c=%.2f tau_c=%+.2f  ||P_F T P_L||=%.6f  /||T||=%.3f  (sv2/sv1=%.2f)   h3Q/this=%.3f"%(
            c,tc,sv[0],sv[0]/normT,sv[1]/sv[0],refQ/sv[0]))
    # also: norm of LL block, FF block, and full
    print("  ev top:", " ".join("%.4f"%v for v in ev[np.argsort(-np.abs(ev))[:5]]))
