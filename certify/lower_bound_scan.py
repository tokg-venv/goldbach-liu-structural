import sys, os, math, json
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, os.path.join(ROOT,"certify"))
import riesz_f as RF

alpha=0.06; beta=0.125
G = RF.GFun(); ng2 = RF.norm_formula(G, 194, alpha, beta)
print("||v_g||^2 =", ng2, " ||v_g|| =", math.sqrt(ng2))
rows=[]
for N in (194, 382):
    print("\n=== N =", N, " b supported in (0, N/10 =", N/10, ") ===")
    print("%-14s %12s %12s %10s %10s" % ("support", "B_N", "||v_f||^2", "||v_f||", "bound"))
    cands = [(3.,10.),(1.5,15.),(2.,19.),(5.,19.),(1.,19.),(3.,19.)] if N==194 else [(3.,10.),(2.,19.),(5.,38.),(19.,38.),(1.,38.),(10.,38.)]
    for (a0,a1) in cands:
        if a1 > N/10 + 1e-12: continue
        F = RF.FFun(N, a0, a1)
        B = RF.B_N_F(N, F); nf2 = RF.norm_formula(F, N, alpha, beta)
        bound = abs(B)/(N*math.sqrt(nf2)*math.sqrt(26.747994580180))
        rows.append(dict(N=N,a0=a0,a1=a1,B=B,nf2=nf2,bound=bound))
        print("b in [%4.1f,%5.1f] %+12.6f %12.8f %10.6f %10.6f" % (a0,a1,B,nf2,math.sqrt(nf2),bound))
    # per-m table of the dominant arithmetic contributions
    print("  per-m: Lambda(m)[Lambda(N-m)-Lambda(N+m)] for m<N/10")
    for m in range(1, int(N/10)+1):
        if math.gcd(m,N)!=1: continue
        val = RF.Lam(m)*(RF.Lam(N-m)-RF.Lam(N+m))
        if abs(val)>1e-9: print("    m=%2d  %+10.5f" % (m,val))
print("\nBOOST: best window candidates")
json.dump(rows, open(os.path.join(ROOT,"certify","lower_bound_scan.json"),"w"), indent=1)