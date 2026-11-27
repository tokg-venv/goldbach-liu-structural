
import json, os, glob, math
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
s=json.load(open(os.path.join(ROOT,"s","c","data","summary.json")))
lines=["N,dt,alpha,S,delta,norm,R_N,thr_h1,thr_hloglog"]
for r in s:
    lines.append("%d,%.2f,%.8f,%.8f,%.8f,%.6f,%.5f,%.6f,%.6f"%(r["N"],r["dt"],r["alpha"],r["S"],r["delta"],r["norm"],r["R"],r["thr1"],r["thrLL"]))
open(os.path.join(ROOT,"s","c","data","results.csv"),"w").write("\n".join(lines)+"\n")
import collections
# binned stats by N
bins=[(2986,4000),(4000,6000),(6000,10000),(10000,15000),(15000,20000),(20000,30000),(30000,40000)]
print("bin, count, mean, min, max, meanR, frac_below_thrLL")
for lo,hi in bins:
    sel=[r for r in s if lo<=r["N"]<hi]
    if not sel: continue
    ns=[r["norm"] for r in sel]
    print("%5d-%5d  %2d  %.3f  %.3f  %.3f  %.3f  %d/%d"%(lo,hi,len(sel),sum(ns)/len(ns),min(ns),max(ns),
        sum(r["R"] for r in sel)/len(sel), sum(1 for r in sel if r["norm"]>r["thrLL"]), len(sel)))
print("total", len(s))
