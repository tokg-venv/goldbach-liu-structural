
import sys, os, json, math, glob, collections
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
import ll_core as LC
primes = set(int(p) for p in LC.primes_upto(200001))
recs = []
for f in sorted(glob.glob(os.path.join(ROOT,"s","c","data","scan_*.jsonl"))):
    for line in open(f):
        line=line.strip()
        if line: recs.append(json.loads(line))
perN = collections.defaultdict(dict)
for r0 in recs:
    if not r0.get("ok"): continue
    r0["norm_true"] = r0["norm"]*r0["dt"]
    perN[r0["N"]][r0["dt"]] = r0
out=[]
for N in sorted(perN):
    dts=perN[N]; dt0=min(dts); r0=dts[dt0]
    S=r0["S"]; lN=math.log(N); d=math.sqrt(S/N)*lN**1.5
    hmax=math.sqrt(N*S/(4*lN**3))
    def thr(h):
        eta=h*h*lN**3/(N*S)
        return (S/(2*h*math.sqrt(1-eta)) if eta<1 else float("nan")), eta
    t1,e1=thr(1.0); hll=math.log(lN); tll,ell=thr(hll); thm,ehm=thr(hmax)
    out.append(dict(N=N,dt=dt0,alpha=r0["alpha"],S=S,delta=d,norm=r0["norm_true"],R=r0["norm_true"]/d,
                    thr1=t1,thrLL=tll,thrHm=thm,hmax=hmax))
json.dump(out, open(os.path.join(ROOT,"s","c","data","summary.json"),"w"), indent=1)
Nls=[r0["N"] for r0 in out]; norms=[r0["norm"] for r0 in out]
print("scanned distinct N = %d  (dt: %s)" % (len(out), collections.Counter(round(r0["dt"],2) for r0 in out)))
print("norm: min %.4f (N=%d)  max %.4f  mean %.4f  median %.4f" % (min(norms),Nls[norms.index(min(norms))],max(norms),sum(norms)/len(norms),sorted(norms)[len(norms)//2]))
print("count norm<0.3: %d ; norm<0.25: %d ; norm<0.2: %d" % (sum(1 for x in norms if x<0.3), sum(1 for x in norms if x<0.25), sum(1 for x in norms if x<0.2)))
print("count R_N>1: %d / %d ; R_N>1.2: %d" % (sum(1 for r0 in out if r0["R"]>1), len(out), sum(1 for r0 in out if r0["R"]>1.2)))
print("S violated (norm>thr) h=1: %d ; h=loglogN: %d ; h=hmax: %d" % (
  sum(1 for r0 in out if r0["norm"]>r0["thr1"]), sum(1 for r0 in out if r0["norm"]>r0["thrLL"]), sum(1 for r0 in out if r0["norm"]>r0["thrHm"])))
def fit(sel):
    xs=[math.log(r0["N"]) for r0 in sel]; ys=[math.log(r0["norm"]) for r0 in sel]
    n=len(xs); mx=sum(xs)/n; my=sum(ys)/n
    sl=sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs)
    res=[y-(my+sl*(x-mx)) for x,y in zip(xs,ys)]
    sd=(sum(e*e for e in res)/(n-2))**0.5; sxx=sum((x-mx)**2 for x in xs)
    return sl, sd/sxx**0.5, n
fam2p=[r0 for r0 in out if r0["N"]%2==0 and r0["N"]//2 in primes and r0["N"]//2>2]
comp=[r0 for r0 in out if r0 not in fam2p]
print("2p  family: n=%d slope=%.3f+-%.3f" % (fit(fam2p)[2], fit(fam2p)[0], fit(fam2p)[1]))
print("other   : n=%d slope=%.3f+-%.3f" % (fit(comp)[2], fit(comp)[0], fit(comp)[1]))
print("\n(S)-violating N for h=loglogN:")
for r0 in out:
    if r0["norm"]>r0["thrLL"]: print("  N=%6d norm=%.4f thrLL=%.4f S=%.3f hmax=%.2f" % (r0["N"],r0["norm"],r0["thrLL"],r0["S"],r0["hmax"]))
print("\nN with norm<0.3:")
for r0 in out:
    if r0["norm"]<0.3: print("  N=%6d norm=%.4f dt=%.2f R=%.3f thrLL=%.4f" % (r0["N"],r0["norm"],r0["dt"],r0["R"],r0["thrLL"]))
print("\nanchors vs s-b (dt=0.1):")
sb={2986:0.621,4006:0.554,10006:0.372,14002:0.338,22054:0.284,30030:0.349}
for N in sorted(sb):
    r0=perN.get(N,{}).get(0.1)
    if r0: print("  N=%6d mine=%.5f  s-b=%.3f" % (N, r0["norm_true"], sb[N]))
print("\ndtab (dt=0.2 vs finest):")
for N in sorted(perN):
    if len(perN[N])>1:
        print("  N=%6d  %s" % (N, ", ".join("dt=%.2f:%.5f"%(k,perN[N][k]["norm_true"]) for k in sorted(perN[N]))))
print("\nfull table (N, dt, norm, R, S, thrLL):")
for r0 in out: print("%7d %.2f %8.4f %7.3f %8.4f %7.4f" % (r0["N"],r0["dt"],r0["norm"],r0["R"],r0["S"],r0["thrLL"]))
