"""u2/addendum.py -- robustness + calibrated-null addenda for task-72."""
import os, sys, json, math
import numpy as np
from scipy import stats, optimize
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
OUT = os.path.join(ROOT, "u2", "out")
sys.path.insert(0, os.path.join(ROOT, "u2"))
rng = np.random.default_rng(20261128)
RES = json.load(open(os.path.join(OUT, "tail_power.json")))
D = RES["data"]
print("data n=", D["n"], "2p=", D["n2p"])

# rebuild the 2p and residual samples from the loaded data via tail_power helpers
import importlib.util
# avoid re-running the module: duplicate minimal loading
import csv
C2 = 0.6601618158468696; S2P = 2 * C2
def factor_powers(n):
    n=int(n); out=[]; d=2
    while d*d<=n:
        if n%d==0:
            e=0
            while n%d==0: n//=d; e+=1
            out.append((d,e))
        d+=1 if d==2 else 2
    if n>1: out.append((n,1))
    return out
def is_prime(n):
    if n<2: return False
    if n%2==0: return n==2
    d=3
    while d*d<=n:
        if n%d==0: return False
        d+=2
    return True
def fam_of(N):
    if N%2: return None
    for K in (2,6,30,210,2310,30030,510510):
        if N%K==0:
            p=N//K
            if p<=1 or not is_prime(p): continue
            mp=max(q for q,e in factor_powers(K))
            if p>mp: return K
    return None
recs=[]
for r in csv.DictReader(open(os.path.join(ROOT,"h2","c","data","combined.csv"))):
    recs.append(dict(N=int(float(r["N"])),c=float(r["c"]),S=float(r["S"]),dt=float(r["dt"]),src="csv"))
for fn in ("scan_S1.jsonl","scan_S2.jsonl","scan_S3.jsonl","scan_S4.jsonl"):
    for line in open(os.path.join(ROOT,"h2","c","data",fn)):
        line=line.strip()
        if not line: continue
        r=json.loads(line)
        recs.append(dict(N=int(r["N"]),c=float(r["c"]),S=float(r["S"]),dt=float(r["dt"]),src="jsonl"))
byN={}
for r in recs:
    N=r["N"]; prev=byN.get(N)
    if prev is None or r["dt"]<prev["dt"]-1e-12: byN[N]=r
    elif abs(r["dt"]-prev["dt"])<1e-12 and prev["src"]!="csv" and r["src"]=="csv": byN[N]=r
data=[byN[n] for n in sorted(byN)]
N=np.array([d["N"] for d in data],float); c=np.array([d["c"] for d in data])
S=np.array([d["S"] for d in data]); logc=np.log(c); logS=np.log(S)
fam=np.array([fam_of(int(x)) for x in N])
m2=fam==2
ly2=logc[m2]; mu2,sd2=float(ly2.mean()),float(ly2.std(ddof=1))
sl,ic,_,_,_=stats.linregress(logS,logc)
aA,bA=float(ic),float(sl); res=logc-(aA+bA*logS); sigA=float(res.std(ddof=2)); zA=res/sigA

def gpd_nll(xi,beta,y):
    n=len(y)
    if beta<=0: return 1e12
    if abs(xi)<1e-12: return n*math.log(beta)+float(np.sum(y))/beta
    z=1.0+xi*np.asarray(y)/beta
    if np.any(z<=0): return 1e12
    return n*math.log(beta)+(1.0+1.0/xi)*float(np.sum(np.log(z)))
def gpd_fit(y):
    y=np.asarray(y,float); n=len(y); ybar=float(y.mean())
    def negll(p): return gpd_nll(p[0],math.exp(p[1]),y)
    def jac(p):
        xi=p[0]; beta=math.exp(p[1]); z=1.0+xi*y/beta
        if np.any(z<=0) or abs(xi)<1e-12: return np.zeros(2)
        lnz=float(np.sum(np.log(z)))
        gb=-n/beta+(1.0+1.0/xi)*float(np.sum(xi*y/beta**2/z))
        gx=lnz/xi**2-(1.0+1.0/xi)*float(np.sum(y/beta/z))
        return -np.array([gx,gb*beta])
    best=None
    for x0 in [(0.1,math.log(ybar)),(0.0,math.log(ybar)),(-0.1,math.log(ybar))]:
        r=optimize.minimize(negll,x0,jac=jac,method="L-BFGS-B",
            bounds=[(-0.49,0.99),(math.log(1e-8),math.log(1e3*max(ybar,1e-6)))])
        if np.isfinite(r.fun) and (best is None or r.fun<best.fun): best=r
    return float(best.x[0]), float(math.exp(best.x[1])), float(best.fun)
def gpdfit_q90(y):
    u=float(np.quantile(y,0.90)); ex=y[y>u]-u
    xi,beta,nll=gpd_fit(ex); nll0=len(ex)*math.log(float(ex.mean()))+len(ex)
    return dict(u=u,n_u=len(ex),xi=xi,beta=beta,LR=max(0.0,2*(nll0-nll)))
def hill(y,k):
    ys=np.sort(np.asarray(y,float))[::-1]
    if ys[k]<=0: return np.nan
    return float(np.mean(np.log(ys[:k]))-math.log(ys[k]))

res={}
# 1) LOO: drop N=90014 from 2p sample
i90014=int(np.where(N==90014)[0][0])
print("90014 in 2p family:", bool(m2[i90014]), " log c=",round(float(logc[i90014]),4))
ly2L=np.delete(ly2, np.where(N[m2]==90014)[0])
fA=gpdfit_q90(ly2); fL=gpdfit_q90(ly2L)
print("2p q90 fit  all n=%d: xi=%+.3f beta=%.4f LR=%.2f"%(len(ly2),fA["xi"],fA["beta"],fA["LR"]))
print("2p q90 fit  LOO n=%d: xi=%+.3f beta=%.4f LR=%.2f"%(len(ly2L),fL["xi"],fL["beta"],fL["LR"]))
res["2p_q90_all"]=fA; res["2p_q90_LOO90014"]=dict(fL, n=int(len(ly2L)))
# 2) calibrated null distributions at the size of the residual sample (n=292) and 2p (n=147)
U90=float(stats.norm.ppf(0.9)); BETA_STD=float(1.0/(stats.norm.pdf(U90)/0.10))
def gpd_rvs(xi,beta,size):
    U=rng.random(size)
    return -beta*np.log(1-U) if abs(xi)<1e-12 else (beta/xi)*((1-U)**(-xi)-1)
def gen_spliced(n,xi,beta,u,w=0.1):
    y=np.empty(n); U=rng.random(n); tail=U<w
    y[tail]=u+gpd_rvs(xi,beta,int(tail.sum()))
    nb=int((~tail).sum())
    if nb: y[~tail]=stats.norm.ppf(rng.random(nb)*(1-w))
    return y
def null_stats(n,B=1200):
    xis=[]; LRs=[]; hills=[]
    for _ in range(B):
        y=rng.normal(0,1,n); f=gpdfit_q90(y)
        xis.append(f["xi"]); LRs.append(f["LR"]); hills.append(hill(y,max(8,int(round(0.1*n)))))
    return np.array(xis),np.array(LRs),np.array(hills)
for n,tag in ((292,"n292"),(147,"n147")):
    x,L,h=null_stats(n)
    print("null %s: xi mean=%+.3f q95=%+.3f | LR q50=%.2f q95=%.2f q99=%.2f | hill q95=%.3f"
          %(tag,x.mean(),np.quantile(x,.95),np.median(L),np.quantile(L,.95),np.quantile(L,.99),np.quantile(h,.95)))
    res["null_"+tag]=dict(n=n,xi_mean=float(x.mean()),xi_q95=float(np.quantile(x,.95)),
                          LR_q50=float(np.median(L)),LR_q95=float(np.quantile(L,.95)),LR_q99=float(np.quantile(L,.99)))
    if tag=="n292":
        # observed z_res stats at q90
        y=zA; f=gpdfit_q90(y)
        print("  observed z_res q90: xi=%+.3f LR=%.2f -> calibrated p(xi)=%.3f p(LR)=%.3f"
              %(f["xi"],f["LR"],float(np.mean(x>=f["xi"])),float(np.mean(L>=f["LR"]))))
        res["zres_q90"]=dict(f, p_xi=float(np.mean(x>=f["xi"])), p_LR=float(np.mean(L>=f["LR"])))
# 3) power vs alternative xi at fixed n (xi-test calibrated by null above)
x147,_,_=null_stats(147,800); c147=float(np.quantile(x147,.95))
xn292,_,_=null_stats(292,800); c292=float(np.quantile(xn292,.95))
def power_at(n,xi_alt,crit,B=300):
    cnt=0
    for _ in range(B):
        y=gen_spliced(n,xi_alt,BETA_STD,U90)
        cnt += gpdfit_q90(y)["xi"]>crit
    return cnt/B
alt={}
for xi_alt in (0.05,0.10,0.17,0.25,0.35):
    alt["%.2f"%xi_alt]=dict(n147=power_at(147,xi_alt,c147,250), n292=power_at(292,xi_alt,c292,250),
                            n600=power_at(600,xi_alt,float(np.quantile(null_stats(600,400)[0],.95)),250))
    print("alt xi=%.2f: power(n=147)=%.2f power(n=292)=%.2f power(n=600)=%.2f"
          %(xi_alt,alt["%.2f"%xi_alt]["n147"],alt["%.2f"%xi_alt]["n292"],alt["%.2f"%xi_alt]["n600"]))
res["power_vs_alt"]=alt
# 4) implied required n for alpha=0.05 power target (~rough via separation/se argument)
res["notes"]="power computed with test: xi_hat(q90) > 95th pct of simulated lognormal null"
json.dump(res, open(os.path.join(OUT,"addendum.json"),"w"), indent=1)
print("wrote u2/out/addendum.json")
