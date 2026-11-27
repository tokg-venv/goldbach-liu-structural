import csv, math, json, os, glob, collections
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
def ordmod(a,p):
    if p==2: return 1
    a%=p
    if a==0: return 0
    o=1; x=a
    while x!=1:
        x=x*a%p; o+=1
        if o>p: return -1
    return o
rows=[]
for r in csv.DictReader(open(os.path.join(ROOT,'s','c','data','results.csv'))):
    try: rows.append(dict(N=int(r['N']), dt=float(r['dt']), S=float(r['S']), c=float(r['R_N'])))
    except Exception: pass
for f in glob.glob(os.path.join(ROOT,'h','a','data','scan_*.jsonl')):
    for line in open(f):
        try:
            d=json.loads(line)
            if 'N' in d and 'c' in d: rows.append(dict(N=int(d['N']), dt=float(d.get('dt',0.1)), S=float(d['S']), c=float(d['c'])))
        except Exception: pass
byd={}
for r in rows:
    N=r['N']
    if N not in byd or (r['dt']<byd[N]['dt']): byd[N]=r
rows=sorted(byd.values(), key=lambda r:r['N'])
n=len(rows); N=np.array([r['N'] for r in rows],float); c=np.array([r['c'] for r in rows]); S=np.array([r['S'] for r in rows])
is2p=(np.abs(S-1.3204)<0.004)
print('2p count', is2p.sum(), 'of', n)
# ord_p(2) analysis on 2p
ps=[int(round(N[i]/2)) for i in range(n)]
ords={}; idxs={}
for i in range(n):
    if is2p[i]:
        p=ps[i]; o=ordmod(2,p); ords[i]=o; idxs[i]=(p-1)//o
print('ord_p(2) distribution among 2p:', collections.Counter([ords[i] for i in ords]).most_common(12))
print('index distribution:', collections.Counter([idxs[i] for i in idxs]).most_common(12))
# group by whether 2 primitive root (index 1) vs 2 is QR (index even) vs odd
classes=collections.defaultdict(list)
for i in ords:
    o=ords[i]; p=ps[i]
    classes['prim2' if o==p-1 else 'notprim'].append(c[i])
    classes['2QR' if pow(2,(p-1)//2,p)==1 else '2QNR'].append(c[i])
    classes['index=1' if (p-1)//o==1 else ('index=2' if (p-1)//o==2 else 'index>2')].append(c[i])
for k,v in classes.items():
    if len(v)>=3: print('  %-12s n=%3d mean=%.4f std=%.4f'%(k,len(v),np.mean(v),np.std(v)))
# correlation of c with log(ord), log(index), log(p-1)
key=[i for i in ords]
x=np.array([np.log(ords[i]) for i in key]); y=c[key]
xi=np.array([np.log(idxs[i]) for i in key]);
print('corr(c, log ord_p2)=%.3f  corr(c, log index)=%.3f'%(np.corrcoef(x,y)[0,1], np.corrcoef(xi,y)[0,1]))
# same for p-1 smoothness: number of prime factors of p-1
smooth=np.array([len(fact(ps[i]-1)) for i in key])
print('corr(c, omega(p-1))=%.3f'%np.corrcoef(smooth,y)[0,1])
# Stheta relation: c vs S within all points
print('corr(c, S)=%.3f, corr(c,1/sqrt(S))=%.3f'%(np.corrcoef(S,c)[0,1], np.corrcoef(1/np.sqrt(S),c)[0,1]))
# remove S effect: c*sqrt(S) vs S
z=c*np.sqrt(S)
print('c*sqrt(S): mean=%.3f std=%.3f ; corr with S = %.3f'%(z.mean(),z.std(),np.corrcoef(S,z)[0,1]))
# for 2p only, check fine-scale pairing: list consecutive 2p N with |dN| small
two=[(N[i],c[i],ps[i]) for i in range(n) if is2p[i]]
print('--- closest 2p pairs (dN<=200):')
two_s=sorted(two)
cands=[]
for i in range(len(two_s)):
    for j in range(i+1,min(i+8,len(two_s))):
        dN=two_s[j][0]-two_s[i][0]
        if dN<=200: cands.append((dN,two_s[i],two_s[j]))
cands.sort(key=lambda t:t[0])
for dN,a,b in cands[:12]:
    print('  dN=%4d N=%6d c=%.4f | N=%6d c=%.4f | dc=%.4f'%(dN,a[0],a[1],b[0],b[1],abs(a[1]-b[1])))
# sanity: fraction >1 binomial test
for lo,hi in [(0,4e4),(4e4,1e6)]:
    m=(N>=lo)&(N<hi)
    k=(c[m]>1).sum(); nn=m.sum()
    print('N in [%g,%g): frac>1 = %d/%d = %.3f'%(lo,hi,k,nn,k/nn))
