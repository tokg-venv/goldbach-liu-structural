import sys, os, math, json
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, ROOT+"/h2/c", ROOT+"/sprint/C", ROOT+"/s/c", ROOT+"/r/n", ROOT+"/h4"]: sys.path.insert(0,d)
import final_scan as FS
res=[]
for N in [40026,60060]:
    r=FS.run(N); res.append(r); b=r["best"]
    print("N=%6d ||T||=%.6f delta=%.6f ||T||/d=%.4f | best c=%.2f Q*=%.6f Q*/T=%.3f Q*/d=%.3f | etaF=%.3f etaG=%.3f INVIS=%.3f"%(
        N,r["normT"],r["delta"],r["ratio"],b["c"],b["Q"],b["Q_over_T"],b["Q_over_delta"],b["etaF"],b["etaG"],b["etaU"]))
json.dump(res,open(ROOT+"/h4/family_scan_hiN.json","w"),indent=1)
print("\n-- T-truncation robustness, N=30030 --")
for T in (10.0,16.0):
    r=FS.run(30030,cs=(0.02,0.05,0.1,0.2,0.3,0.5),T=T); b=r["best"]
    print("T=%.0f ||T||=%.6f best c=%.2f Q*=%.6f Q*/T=%.3f etaG=%.3f INVIS=%.3f"%(
        T,r["normT"],b["c"],b["Q"],b["Q_over_T"],b["etaG"],b["etaU"]))
