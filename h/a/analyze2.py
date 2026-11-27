
import sys, os, json, glob, csv, math
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
HERE = os.path.join(ROOT,"h","a"); DATA=os.path.join(HERE,"data"); OUT=os.path.join(HERE,"analysis")
os.makedirs(OUT, exist_ok=True)

def load_new():
    d={}
    for f in sorted(glob.glob(os.path.join(DATA,"scan_*.jsonl"))):
        for line in open(f):
            line=line.strip()
            if line:
                r=json.loads(line)
                d[(r["N"],r["T"],r["dt"])]=r
    return list(d.values())

def load_129():
    rows=[]
    p=os.path.join(ROOT,"s","c","data","results.csv")
    for r in csv.DictReader(open(p)):
        try: rows.append(dict(N=int(r["N"]),dt=float(r["dt"]),S=float(r["S"]),delta=float(r["delta"]),
                              norm=float(r["norm"]),c=float(r["R_N"]),src="results.csv(129pt)"))
        except Exception: pass
    return rows

def load_prev():
    prev=[]; p=os.path.join(ROOT,"sprint","C","scan2p.csv")
    if os.path.exists(p):
        for r in csv.DictReader(open(p)):
            prev.append(dict(N=int(r["N"]),c=float(r["c"]),norm=float(r["normT"]),delta=float(r["delta"]),
                             S=float(r["S"]),dt=0.1,T=10.0,family=r["family"],src="sprintC(pre-existing)"))
    return prev

def load_base():
    acc=json.load(open(os.path.join(DATA,"acceptance.json")))
    return [dict(N=r["N"],c=r["c"],norm=r["norm"],delta=r["delta"],S=r["S"],dt=0.1,T=10.0,
                 family=("2p" if r["N"]!=30030 else "composite"),src="baseline6") for r in acc["baseline6"]]

def linfit(x,y):
    x=np.asarray(x,float); y=np.asarray(y,float); n=len(x)
    A=np.vstack([np.ones(n),x]).T; coef,*_=np.linalg.lstsq(A,y,rcond=None); a,b=coef
    res=y-A@coef; s2=res@res/max(n-2,1); Sxx=((x-x.mean())**2).sum()
    se=math.sqrt(s2/Sxx) if Sxx>0 else float("inf")
    return dict(a=float(a),b=float(b),se=float(se),n=int(n),sigma=float(math.sqrt(res@res/max(n,1))))

def desc(rows):
    c=np.array([r["c"] for r in rows]); N=np.array([r["N"] for r in rows],float)
    return dict(n=len(rows),Nmin=float(N.min()),Nmax=float(N.max()),mean=float(c.mean()),
                std=float(c.std(ddof=1)) if len(c)>1 else 0.0,cmin=float(c.min()),cmax=float(c.max()))

def binned(rows):
    c=np.array([r["c"] for r in rows]); N=np.array([r["N"] for r in rows],float)
    out=[]
    for lo,hi in [(3e2,3e3),(3e3,1e4),(1e4,3e4),(3e4,1e5),(1e5,3e5),(3e5,1e6),(1e6,1e7)]:
        m=(N>=lo)&(N<hi)
        if m.sum(): out.append(dict(lo=lo,hi=hi,n=int(m.sum()),mean=float(c[m].mean()),
                                    std=float(c[m].std(ddof=1)) if m.sum()>1 else 0.0))
    return out

new=load_new(); base=load_base(); prev=load_prev(); r129=load_129()
newT10=[r for r in new if r["T"]==10.0 and r["dt"]==0.1]
newT20=[r for r in new if r["T"]==20.0]
newdt05=[r for r in new if r["dt"]==0.05]
# classify new points explicitly (by construction)
NEW2P=set([39994,59978,74986,90014,90026,140002,200006,300002,500014,700006,1000018])
NEWCOMP=set([510510,690690])
NEW2P2=set([302642])
for r in newT10:
    if r["N"] in NEW2P: r["fam"]="2p"
    elif r["N"] in NEWCOMP: r["fam"]="composite"
    elif r["N"] in NEW2P2: r["fam"]="2p2"
    elif r["N"]==114994: r["fam"]="2p_q"
    else: r["fam"]="other"
P2P_new=[r for r in newT10 if r.get("fam")=="2p"]
P2P_base=[r for r in base if r.get("family")=="2p"]
P2P_prev=[r for r in prev]   # sprint/C points are 2p (N=2*prime)
# 129pt 2p subset: S close to 2C2*(p-1)/(p-2). identify 2p by factoring N/2 (quick trial div)
def isprime(n):
    if n<2: return False
    if n%2==0: return n==2
    d=3
    while d*d<=n:
        if n%d==0: return False
        d+=2
    return True
r129_2p=[r for r in r129 if r["N"]%2==0 and isprime(r["N"]//2)]
# also include high-composite 129 points as composite family
r129_comp=[r for r in r129 if r not in r129_2p]

res={}
res["new_T10"]=sorted(newT10,key=lambda r:r["N"])
res["new_T20"]=newT20; res["new_dt005"]=newdt05
res["desc"]={
 "new_2p_T10": desc(P2P_new),
 "base6_2p": desc(P2P_base),
 "prev_2p": desc(P2P_prev),
 "129pt_2p": desc(r129_2p),
 "129pt_all": desc(r129),
 "combined_2p_129+new": desc(r129_2p+P2P_new),
 "combined_2p_all": desc(r129_2p+P2P_new+P2P_prev+P2P_base),
 "new_composite": desc([r for r in newT10 if r.get("fam")=="composite"]),
 "129pt_composite": desc(r129_comp),
}
# fits (log-log slope on c vs N; c vs lnN; c vs lnlnN)
def fits(rows,label):
    N=np.array([r["N"] for r in rows],float); c=np.array([r["c"] for r in rows])
    return dict(label=label,
        loglog=linfit(np.log(N),np.log(c)),
        c_lnN=linfit(np.log(N),c),
        c_lnlnN=linfit(np.log(np.log(N)),c),
        bins=binned(rows))
def dedupe(rows):
    d={}
    for r in rows: d[r["N"]]=r
    return list(d.values())
ALL2P = dedupe(r129_2p+P2P_new+P2P_prev+P2P_base)
hi_new=[r for r in P2P_new if r["N"]>=1e5]
res["fits"]={
 "highN_2p_new (N>=1e5)": fits(hi_new,"high-N 2p new") if len(hi_new)>=3 else None,
 "new_2p_T10": fits(P2P_new,"new 2p T10 dt01"),
 "combined_2p_129+new": fits(dedupe(r129_2p+P2P_new),"129pt 2p + new 2p"),
 "combined_2p_all": fits(ALL2P,"all 2p"),
 "129pt_2p": fits(r129_2p,"129pt 2p"),
}
res["desc"]["combined_2p_all"]=desc(ALL2P)
# T bias table
tb=[]
for r in newT20:
    m=[q for q in new if q["N"]==r["N"] and np.isclose(q["T"],10.0) and np.isclose(q["dt"],r["dt"])]
    if m: tb.append(dict(N=r["N"],c10=m[0]["c"],c20=r["c"],rel=(r["c"]-m[0]["c"])/m[0]["c"]))
res["T_bias"]=tb
# dt bias table
db=[]
for r in newdt05:
    m=[q for q in new if q["N"]==r["N"] and np.isclose(q["T"],r["T"]) and np.isclose(q["dt"],0.1)]
    if m: db.append(dict(N=r["N"],c_dt01=m[0]["c"],c_dt005=r["c"],rel=(r["c"]-m[0]["c"])/m[0]["c"]))
res["dt_bias"]=db
# Theta(S) safety: eta with h=loglogN, Theta and margin
th=[]
for r in (P2P_new+P2P_base+P2P_prev):
    N=r["N"]; S=r["S"]; h=math.log(max(math.log(N),math.e))
    eta=min(h*h*math.log(N)**3/(N*S),0.25); Theta=1/(2*math.sqrt(eta*(1-eta)))
    th.append(dict(N=N,c=r["c"],eta=eta,Theta=Theta,rho=r["c"]/Theta))
res["theta_check"]=th
json.dump(res,open(os.path.join(OUT,"analysis2.json"),"w"),indent=1,ensure_ascii=False)

print("=== new T=10 dt=0.1 points ===")
for r in sorted(newT10,key=lambda x:x["N"]):
    print("  %-10s N=%-8d c=%.4f norm=%.6f delta=%.6f S=%.4f  %.0fs"%(r.get("fam","?"),r["N"],r["c"],r["norm"],r["delta"],r["S"],r.get("secs",0)))
print("=== desc ===")
for k,v in res["desc"].items():
    print("  %-26s n=%3d N=[%.0f,%.0f] mean=%.4f std=%.4f [%.3f,%.3f]"%(k,v["n"],v["Nmin"],v["Nmax"],v["mean"],v["std"],v["cmin"],v["cmax"]))
print("=== fits ===")
for k,v in res["fits"].items():
    print("  %-24s log-log slope=%.4f +- %.4f | c=%.4f+(%.4f+-%.4f)lnN | c=%.4f+(%.4f+-%.4f)lnlnN"%(
      k,v["loglog"]["b"],v["loglog"]["se"],v["c_lnN"]["a"],v["c_lnN"]["b"],v["c_lnN"]["se"],v["c_lnlnN"]["a"],v["c_lnlnN"]["b"],v["c_lnlnN"]["se"]))
    print("     bins:",[(int(b["lo"]),b["n"],round(b["mean"],3)) for b in v["bins"]])
print("T bias:",json.dumps(tb))
print("dt bias:",json.dumps(db))
print("theta:",[(t["N"],round(t["c"],3),round(t["Theta"],3),round(t["rho"],3)) for t in th])
