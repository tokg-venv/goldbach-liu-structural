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
new=[]
for f in glob.glob(os.path.join(ROOT,'h2','c','data','scan_S*.jsonl')):
    for line in open(f):
        try: new.append(json.loads(line))
        except Exception: pass
byd={}
for r in new: byd[r['N']]=r
new=sorted(byd.values(), key=lambda r:r['N'])
for r in new:
    r['omega']=len(r['fac']); r['sqfree']=int(all(e==1 for q,e in r['fac']))
    r['maxp']=max(q for q,e in r['fac'])
old=[]
for rr in csv.DictReader(open(os.path.join(ROOT,'s','c','data','results.csv'))):
    try: old.append(dict(N=int(rr['N']), dt=float(rr['dt']), S=float(rr['S']), c=float(rr['R_N'])))
    except Exception: pass
for f in glob.glob(os.path.join(ROOT,'h','a','data','scan_*.jsonl')):
    for line in open(f):
        try:
            d=json.loads(line)
            if 'N' in d and 'c' in d: old.append(dict(N=int(d['N']), dt=float(d.get('dt',0.1)), S=float(d['S']), c=float(d['c'])))
        except Exception: pass
ob={}
for r in old:
    N=r['N']
    if N not in ob or (r['dt']<ob[N]['dt']): ob[N]=r
old=sorted(ob.values(), key=lambda r:r['N'])
N=np.array([r['N'] for r in old]+[r['N'] for r in new],float)
c=np.array([r['c'] for r in old]+[r['c'] for r in new])
S=np.array([r['S'] for r in old]+[r['S'] for r in new])
om=np.array([len(fact(n)) for n in N],float)
print('n=',len(c))
# 1) exponent of S dependence: log c = a + b log S  (b=-0.5 means pure delta normalization)
for name,m in [('all',np.ones(len(c),bool)),('N<1e5',N<1e5),('new only dt=0.1',None)]:
    if m is None: continue
    b,a=np.polyfit(np.log(S[m]),np.log(c[m]),1)
    print('  log c vs log S: %s n=%d slope b=%.3f (b=-0.5 pure delta)'%(name,m.sum(),b))
# within-window regressions
for lo,hi,tag in [(2986,3220,'W3000'),(6000,6300,'W6000'),(20000,20200,'W20000'),(50000,50100,'W50000')]:
    m=(N>=lo)&(N<hi)
    if m.sum()>=8:
        b,a=np.polyfit(np.log(S[m]),np.log(c[m]),1)
        res=np.log(c[m])-(a+b*np.log(S[m]))
        omw=om[m]; nw=N[m]
        # correlations of residual with descriptors
        def pc(x):
            if np.std(x)<1e-12: return float('nan')
            return float(np.corrcoef(x,res)[0,1])
        print('  %s n=%d: slope(b vs S)=%.3f  var_explained=%.2f  resid_corr: omega=%+.3f logmaxp=%+.3f logN=%+.3f'%(tag,m.sum(),b,1-np.var(res)/np.var(np.log(c[m])),pc(omw),pc(np.log(np.array([max(q for q,e in fact(x)) for x in nw],float))),pc(np.log(nw))))
        # 2p-only std in window
        m2=m&(np.abs(S-1.3204)<0.004)
        if m2.sum()>=5: print('     2p in window: n=%d mean=%.4f std=%.4f'%(m2.sum(),c[m2].mean(),c[m2].std()))
# 2) residual after global S-fit: correlate with omega, maxp, sqfree, mod descriptors
b,a=np.polyfit(np.log(S),np.log(c),1)
res=np.log(c)-(a+b*np.log(S))
sq=np.array([1.0 if all(e==1 for q,e in fact(n)) else 0.0 for n in N])
maxp=np.array([fact(n)[-1][0] for n in N],float)
print('global fit b=%.3f; residual std=%.4f'%(b,res.std()))
for nm,x in [('omega',om),('logmaxp',np.log(maxp)),('sqfree',sq),('log N',np.log(N))]:
    print('  resid corr %-8s r=%+.3f'%(nm,float(np.corrcoef(x,res)[0,1])))
# 3) 2p residual: descriptors (mod classes, ord2, legendre) on residual
is2=(np.abs(S-1.3204)<0.004)
pp=np.array([int(round(x/2)) for x in N],float)
res2=res[is2]; c2=c[is2]; p2=pp[is2]
def ordmod(a,p):
    if p==2: return 1
    a%=p; o=1; x=a
    while x!=1: x=x*a%p; o+=1
    return o
ords=np.array([ordmod(2,int(p)) for p in p2],float)
idxs=(p2-1)/ords
print('2p residual (n=%d): corr with log ord2=%+.3f log index=%+.3f omega(p-1)=%+.3f'%(len(res2),float(np.corrcoef(np.log(ords),res2)[0,1]),float(np.corrcoef(np.log(idxs),res2)[0,1]),float(np.corrcoef([len(fact(p-1)) for p in p2],res2)[0,1])))
# 4) variance decomposition: how much of c variance is 'size/window' vs 'within-window'
print('--- variance decomposition (2p only):')
m=is2
print('  2p total: n=%d mean=%.4f std=%.4f'%(m.sum(),c[m].mean(),c[m].std()))
# group by N decade
for lo,hi in [(0,1e4),(1e4,3e4),(3e4,1e5),(1e5,1e6)]:
    mm=m&(N>=lo)&(N<hi)
    if mm.sum()>2: print('    [%.0e,%.0e) n=%2d mean=%.3f std=%.3f'%(lo,hi,mm.sum(),c[mm].mean(),c[mm].std()))
# 5) how much of nT variation is explained by trP (new data only)
nn=[r for r in new if 'trP' in r]
if len(nn)>20:
    nT=np.array([r['norm'] for r in nn]); trP=np.array([r['trP'] for r in nn]); SS=np.array([r['S'] for r in nn])
    A=np.column_stack([np.ones(len(nT)),np.log(trP),np.log(SS)])
    coef,resid,rank,sv=np.linalg.lstsq(A,np.log(nT),rcond=None)
    pred=A@coef
    print('--- log nT = %.3f + %.3f log trP + %.3f log S ; R2=%.3f'%(coef[0],coef[1],coef[2],1-np.var(np.log(nT)-pred)/np.var(np.log(nT))))
    # 2p subset only
    m2=np.abs(SS-1.3204)<0.004
    if m2.sum()>5: print('    2p-only corr(log nT, log trP)=%+.3f'%float(np.corrcoef(np.log(trP[m2]),np.log(nT[m2]))[0,1]))
