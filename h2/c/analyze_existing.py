import csv, math, json, os, itertools, collections
import numpy as np
ROOT='/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想'
def fact(n):
    n=int(n); out=[]; d=2
    while d*d<=n:
        if n%d==0:
            e=0
            while n%d==0: n//=d; e+=1
            out.append((d,e))
        d+=1 if d==2 else 2
    if n>1: out.append((n,1))
    return out
def mertens_S(N):
    # S(N)=2*C2*prod_{p|N,p>2}(p-1)/(p-2)
    C2=0.6601618158468696
    s=2*C2
    for p,e in fact(N):
        if p>2: s*= (p-1)/(p-2)
    return s
def legendre(a,p):
    r=pow(int(a),(p-1)//2,p)
    return 1 if r==1 else (-1 if r==p-1 else 0)

rows=[]
for r in csv.DictReader(open(os.path.join(ROOT,'s','c','data','results.csv'))):
    try: rows.append(dict(N=int(r['N']), dt=float(r['dt']), S=float(r['S']), c=float(r['R_N'])))
    except Exception: pass
# h/a new points (dt=0.1)
import glob
for f in glob.glob(os.path.join(ROOT,'h','a','data','scan_*.jsonl')):
    for line in open(f):
        try:
            d=json.loads(line)
            if 'N' in d and 'c' in d: rows.append(dict(N=int(d['N']), dt=float(d.get('dt',0.1)), S=float(d['S']), c=float(d['c'])))
        except Exception: pass
# dedup by N keep dt=0.1 if duplicate
byd={}
for r in rows:
    N=r['N']
    if N not in byd or (r['dt']<byd[N]['dt']): byd[N]=r
rows=sorted(byd.values(), key=lambda r:r['N'])
print('n pts', len(rows))
N=np.array([r['N'] for r in rows],float); c=np.array([r['c'] for r in rows]); S=np.array([r['S'] for r in rows]); dt=np.array([r['dt'] for r in rows])
om=np.array([len(fact(n)) for n in N]); sqfree=np.array([1 if all(e==1 for p,e in fact(n)) else 0 for n in N])
maxp=np.array([fact(n)[-1][0] for n in N],float)
print('overall mean %.4f std %.4f median %.4f min %.3f max %.3f skew %.2f kurt %.2f'%(c.mean(),c.std(),np.median(c),c.min(),c.max(),float(((c-c.mean())**3).mean()/c.std()**3),float(((c-c.mean())**4).mean()/c.std()**4-3)))
print('quantiles', np.round(np.quantile(c,[0.05,0.25,0.5,0.75,0.95,1.0]),4))
print('frac>1', (c>1).mean(), 'frac>1.3',(c>1.3).mean())
# bins by N
print('--- N bins:')
for lo,hi in [(0,5e3),(5e3,1e4),(1e4,2e4),(2e4,3.8e4),(3.8e4,1e5),(1e5,1e6)]:
    m=(N>=lo)&(N<hi)
    if m.sum(): print('  [%6.0f,%6.0f) n=%3d mean=%.4f std=%.4f med=%.4f frac>1=%.2f'%(lo,hi,m.sum(),c[m].mean(),c[m].std(),np.median(c[m]),(c[m]>1).mean()))
# correlations with candidates
def corr(x,y):
    m=np.isfinite(x)&np.isfinite(y)
    return float(np.corrcoef(x[m],y[m])[0,1]), float(np.corrcoef(np.log(x[m]),np.log(y[m]))[0,1]) if (x[m]>0).all() and (y[m]>0).all() else float('nan')
print('--- correlations (c vs X):')
for name,x in [('S',S),('omega',om+0.0),('maxp',maxp),('sqfree',sqfree+0.0),('N',N),('logN',np.log(N))]:
    r1,r2=corr(c,x)
    print('  %-8s pearson=%.3f  spearman-ish(log)=%.3f'%(name,r1,r2))
# 2p subset
is2p=(np.abs(S-1.3204)<0.004)
print('--- 2p subset n=%d mean=%.4f std=%.4f'%(is2p.sum(),c[is2p].mean(),c[is2p].std()))
print('--- composite (S>1.4) n=%d mean=%.4f std=%.4f'%(((S>1.4)).sum(), c[S>1.4].mean(), c[S>1.4].std()))
# 2p mod class tests
P=np.array([int(r['N']//2) for r in rows])
print('--- 2p mod class means (2p subset):')
for q in [3,4,5,7,8,11,12,16]:
    res=collections.defaultdict(list)
    for i in range(len(rows)):
        if is2p[i]: res[int(P[i]%q)].append(c[i])
    base=c[is2p]
    line='  mod %2d: '%q
    for a in sorted(res):
        if len(res[a])>=5: line+=' r%d(n=%d,%.3f)'%(a,len(res[a]),np.mean(res[a]))
    print(line)
# legendre symbol tests
print('--- 2p Legendre (2/p),(3/p),(5/p) class means:')
for a in [2,3,5]:
    res=collections.defaultdict(list)
    for i in range(len(rows)):
        if is2p[i]: res[legendre(a,int(P[i]))].append(c[i])
    print('  (%d/p): '%a+' '.join('%s(n=%d,mean=%.3f)'%(k,len(v),np.mean(v)) for k,v in sorted(res.items()) if len(v)>=5))
# neighbor analysis: pairs within dense small window
order=np.argsort(N)
print('--- fine-scale: c̄ autocorrelation in N')
for D in [2,4,10,20,50,100,500]:
    diffs=[]; diffs_rand=[]
    for i in range(len(rows)):
        for j in range(i+1,len(rows)):
            if N[j]-N[i]==D and dt[i]==dt[j]: diffs.append(abs(c[j]-c[i]))
    if diffs: print('  |dN|=%3d  n=%3d mean|dc|=%.4f  std|dc|=%.4f'%(D,len(diffs),np.mean(diffs),np.std(diffs)))
# global neighbor pairs |dN|<=4
paird=[]
for i in range(len(rows)):
    for j in range(i+1,min(i+4,len(rows))):
        if N[j]-N[i]<=4 and dt[i]==dt[j]: paird.append(abs(c[j]-c[i]))
print('  |dN|<=4: n=%d mean|dc|=%.4f max=%.4f'%(len(paird),np.mean(paird),max(paird)))
