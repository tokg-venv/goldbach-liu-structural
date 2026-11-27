
import sys, os, math, json
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, ROOT)
import ll_core as LC
def is_sqfree(m):
    n=m; p=2
    while p*p<=n:
        if n%p==0:
            n//=p
            if n%p==0: return False
            while n%p==0: n//=p
        p+=1
    return True
def factor(m):
    fs=[]; n=m; d=3
    while d*d<=n:
        if n%d==0: fs.append(d); n//=d
        else: d+=2
    if n>1: fs.append(n)
    return fs
def phi(m):
    r=m
    for p in factor(m): r=r//p*(p-1)
    return r
pr=[int(p) for p in LC.primes_upto(100001) if p>2]
prset=set(pr)
# G1: dense small squarefree m in [1493,1610]
G1=[2*m for m in range(1493,1611,2) if is_sqfree(m)]
# G2: 2p, p log-spaced 1600..5500
def logsample(vals, lo, hi, k):
    import bisect
    out=[]
    for i in range(k):
        target=lo*(hi/lo)**(i/(k-1))
        j=bisect.bisect_left(vals,target); cand=[vals[min(j,len(vals)-1)],vals[max(j-1,0)]]
        out.append(min(cand,key=lambda x:abs(math.log(x/target))))
    return sorted(set(out))
G2=[2*p for p in logsample([p for p in pr if 1600<=p<=5500],1600,5500,30)]
G3=[2*p for p in logsample([p for p in pr if 5500<p<=11000],5500,11000,12)]
G5=[2*p for p in logsample([p for p in pr if 11000<p<=25000],11000,25000,10)]
# G4: composite squarefree odd m, phi in [1800,9000], N=2m<=1e5, log-spaced variety
cand=[]
import itertools
oddpr=[p for p in pr if 3<=p<=1000]
for r in (2,3,4):
    for comb in itertools.combinations(oddpr[:60], r):
        m=1
        for p in comb: m*=p
        if m<1493 or 2*m>100000: continue
        ph=phi(m)
        if 1800<=ph<=9000 and is_sqfree(m): cand.append((m,ph))
cand=sorted(set(cand), key=lambda x: x[1])
# log-space by phi
G4=[]
ks=28
for i in range(ks):
    t=1800*(9000/1800)**(i/(ks-1))
    G4.append(2*min(cand,key=lambda x:abs(math.log(x[1]/t)))[0])
G4=sorted(set(G4))
out=dict(G1=sorted(set(G1)),G2=sorted(set(G2)),G3=sorted(set(G3)),G4=G4,G5=sorted(set(G5)))
json.dump(out, open(os.path.join(ROOT,"s","c","data","Nlists.json"),"w"), indent=1)
for k,v in out.items(): print(k, len(v), v[:6], "...", v[-3:])
