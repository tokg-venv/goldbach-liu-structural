import sys, os, math, json
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, os.path.join(ROOT,"certify"))
import riesz_f as RF
alpha=0.06; beta=0.125
G = RF.GFun(); ng2 = RF.norm_formula(G, 194, alpha, beta)
res=[]
for N in (194, 382):
    best=None
    # compact C-inf bump windows [a1-H, a1] etc, keep inside (0,N/10)
    cent = [m for m in range(1,int(N/10)) if abs(RF.Lam(m)*(RF.Lam(N-m)-RF.Lam(N+m)))>3]
    print("N=%d: candidate m (|Delta|>3): %s" % (N, cent))
    for m0 in cent:
        for H in [1.5,2.,2.5,3.,4.,5.,6.,8.,10.]:
            for frac in [0.35,0.5,0.65]:
                a0 = m0-frac*H; a1 = m0+(1-frac)*H
                if a0 < 0.2 or a1 > N/10: continue
                F = RF.FFun(N,a0,a1)
                B = RF.B_N_F(N,F)
                if abs(B)<1e-9: continue
                nf2 = RF.norm_formula(F,N,alpha,beta)
                bd = abs(B)/(N*math.sqrt(nf2)*math.sqrt(ng2))
                res.append(dict(N=N,m0=m0,H=H,a0=a0,a1=a1,B=B,nf2=nf2,bound=bd))
                if best is None or bd>best["bound"]: best=res[-1]
    print("   BEST N=%d: bound=%.5f  m0=%d support=[%.2f,%.2f] B=%+.4f ||vf||=%.4f" %
          (N,best["bound"],best["m0"],best["a0"],best["a1"],best["B"],math.sqrt(best["nf2"])))
json.dump(res, open(os.path.join(ROOT,"certify","lower_bound_opt.json"),"w"), indent=1)
# global best
best=sorted(res,key=lambda r:-r["bound"])[:8]
for r in best:
    print("  N=%d bound=%.5f m0=%d H=%.1f [%.2f,%.2f] B=%+.4f ||vf||=%.4f" % (r["N"],r["bound"],r["m0"],r["H"],r["a0"],r["a1"],r["B"],math.sqrt(r["nf2"])))