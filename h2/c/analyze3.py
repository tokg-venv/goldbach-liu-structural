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

# ---------- load new data ----------
new=[]
for f in glob.glob(os.path.join(ROOT,'h2','c','data','scan_S*.jsonl')):
    for line in open(f):
        try: new.append(json.loads(line))
        except Exception: pass
byd={}
for r in new: byd[r['N']]=r
new=sorted(byd.values(), key=lambda r:r['N'])
print('NEW points:', len(new))
if len(new)==0: raise SystemExit
for r in new:
    r['omega']=len(r['fac']); r['sqfree']=int(all(e==1 for q,e in r['fac']))
    r['maxp']=max(q for q,e in r['fac']); r['is2p']=int(len(r['fac'])==2 and r['fac'][0][0]==2 and r['fac'][0][1]==1)

# ---------- load existing ----------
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
print('EXISTING points:', len(old))

# ---------- COMBINED ----------
N=np.array([r['N'] for r in old]+[r['N'] for r in new],float)
c=np.array([r['c'] for r in old]+[r['c'] for r in new])
S=np.array([r['S'] for r in old]+[r['S'] for r in new])
dt=np.array([r['dt'] for r in old]+[r['dt'] for r in new])
om=np.array([len(fact(n)) for n in N],float)
sqfree=np.array([1.0 if all(e==1 for q,e in fact(n)) else 0.0 for n in N])
maxp=np.array([fact(n)[-1][0] for n in N],float)
print('COMBINED n=%d  mean=%.4f std=%.4f median=%.4f'%(len(c),c.mean(),c.std(),np.median(c)))
print('  frac>1=%.3f  frac>1.3=%.3f  max=%.3f min=%.3f'%((c>1).mean(),(c>1.3).mean(),c.max(),c.min()))
print('  quantiles 5/25/50/75/95/99:', np.round(np.quantile(c,[.05,.25,.5,.75,.95,.99]),3))
sk=float(((c-c.mean())**3).mean()/c.std()**3); ku=float(((c-c.mean())**4).mean()/c.std()**4-3)
print('  skew=%.2f excess kurt=%.2f'%(sk,ku))

# ---------- correlations ----------
def pr(x,y):
    x=np.asarray(x,float); y=np.asarray(y,float)
    return float(np.corrcoef(x,y)[0,1])
print('--- Pearson corr with c:')
for nm,x in [('S',S),('omega',om),('log maxp',np.log(maxp)),('sqfree',sqfree),('logN',np.log(N))]:
    print('  %-9s r=%+.3f'%(nm,pr(x,c)))
# partial correlation omega | S
def partial(x,y,z):
    rx=x-np.polyval(np.polyfit(z,x,1),z); ry=y-np.polyval(np.polyfit(z,y,1),z)
    return pr(rx,ry)
print('  partial corr(omega,c | S) = %+.3f'%partial(om,c,S))
print('  partial corr(S,c | omega) = %+.3f'%partial(S,c,om))
print('  partial corr(maxp,c | S) = %+.3f'%partial(np.log(maxp),c,S))

# ---------- new-data component analysis ----------
if len(new)>=10:
    cn=np.array([r['c'] for r in new]); nn=np.array([r['N'] for r in new],float)
    nP=np.array([r['nP'] for r in new]); nD=np.array([r['nD'] for r in new]); nK=np.array([r['nK'] for r in new]); nDK=np.array([r['nDK'] for r in new])
    trP=np.array([r['trP'] for r in new]); gm=np.array([r['g2mean'] for r in new]); gq=np.array([r['g2q99'] for r in new])
    print('--- NEW component stats: nP %.1f-%.1f  nD %.1f-%.1f  nK %.1f-%.1f  nDK %.1f-%.1f  nT %.3f-%.3f'%(nP.min(),nP.max(),nD.min(),nD.max(),nK.min(),nK.max(),nDK.min(),nDK.max(),np.array([r['norm'] for r in new]).min(),np.array([r['norm'] for r in new]).max()))
    print('--- corr(c, component):')
    for nm,x in [('nP',nP),('nD',nD),('nK',nK),('nDK',nDK),('trP',trP),('g2mean',gm),('g2q99',gq),('logN',np.log(nn))]:
        print('  %-8s r=%+.3f'%(nm,pr(x,cn)))
    print('--- corr(nT, component):')
    nT=np.array([r['norm'] for r in new])
    for nm,x in [('nP',nP),('nDK',nDK),('nK',nK),('trP',trP),('g2mean',gm),('g2max',np.array([r['g2max'] for r in new]))]:
        print('  %-8s r=%+.3f'%(nm,pr(x,nT)))
    # cancellation quality: nT/(nP-nDK)?? nP-nDK not a norm; use nT/max(nP,nDK)
    q=nT/np.maximum(nP,nDK)
    print('--- cancellation ratio nT/max(nP,nDK): mean=%.5f std=%.5f  corr with c=%.3f'%(q.mean(),q.std(),pr(q,cn)))
    # does c correlate with window-local structure?
    for lo,hi,tag in [(6000,6300,'W6000'),(20000,20200,'W20000'),(50000,50100,'W50000')]:
        m=(nn>=lo)&(nn<hi)
        if m.sum()>=5:
            print('  window %s n=%d: c mean=%.4f std=%.4f  corr(c,omega)=%+.3f corr(c,S)=%+.3f'%(tag,m.sum(),cn[m].mean(),cn[m].std(),pr(np.array([r['omega'] for r in new])[m],cn[m]),pr(np.array([r['S'] for r in new])[m],cn[m])))

# ---------- window/local structure on combined ----------
print('--- local fine-scale on combined:')
srt=np.argsort(N)
for D in [2,4,8,12,20,50,200]:
    ds=[abs(c[j]-c[i]) for ii,i in enumerate(srt) for j in srt[ii+1:ii+12] if N[j]-N[i]==D]
    if ds: print('  dN=%3d n=%3d mean|dc|=%.4f'%(D,len(ds),np.mean(ds)))
for lo,hi,tag in [(2986,3220,'dense2986-3220'),(6000,6300,'dense6000-6300'),(20000,20200,'dense20000-20200')]:
    m=(N>=lo)&(N<hi)
    if m.sum()>3: print('  %s: n=%d mean=%.4f std=%.4f'%(tag,m.sum(),c[m].mean(),c[m].std()))

# ---------- 2p mod classes (combined, dt-homogeneous where possible) ----------
two=[(N[i],c[i],int(round(N[i]/2))) for i in range(len(N)) if abs(S[i]-1.3204)<0.004]
print('--- 2p mod class tests (n=%d):'%len(two))
cc=np.array([t[1] for t in two]); pp=np.array([t[2] for t in two])
for q in [3,4,5,7,8,11,12]:
    groups=collections.defaultdict(list)
    for p,v in zip(pp,cc): groups[int(p%q)].append(v)
    line='  mod%2d: '%q
    for a in sorted(groups):
        if len(groups[a])>=8: line+=' r%d(n=%d,%.3f)'%(a,len(groups[a]),np.mean(groups[a]))
    print(line)
# permutation test for max class spread among mod 7 groups
def perm_test(pp,cc,q,nperm=2000):
    groups=collections.defaultdict(list)
    for p,v in zip(pp,cc): groups[int(p%q)].append(v)
    obs=max(abs(np.mean(v)-cc.mean()) for v in groups.values() if len(v)>=8)
    keys=list(groups)
    cnt=0
    rng=np.random.default_rng(0)
    for _ in range(nperm):
        perm=rng.permutation(cc)
        gg=collections.defaultdict(list)
        for (p,v) in zip(pp,perm): gg[int(p%q)].append(v)
        st=max(abs(np.mean(v)-perm.mean()) for v in gg.values() if len(v)>=8)
        if st>=obs: cnt+=1
    return obs,cnt/nperm
for q in [3,5,7,8]:
    obs,pv=perm_test(pp,cc,q)
    print('  permutation test mod%d: max|class mean - overall| = %.4f  p=%.3f'%(q,obs,pv))

# ---------- trend / family growth tests ----------
print('--- trend tests:')
is2=(np.abs(S-1.3204)<0.004)
for name,m in [('all',np.ones(len(c),bool)),('2p',is2),('composite(S>1.4)',S>1.4)]:
    if m.sum()>=6:
        sl=np.polyfit(np.log(N[m]),np.log(c[m]),1)[0]
        sl2=np.polyfit(N[m],c[m],1)[0]
        print('  %-16s n=%3d loglog slope=%+.4f  linear slope=%+.3f  mean=%.4f std=%.4f'%(name,m.sum(),sl,sl2,c[m].mean(),c[m].std()))
# max vs N decade (tail growth?)
print('--- tail by N decade:')
for lo,hi in [(3e3,1e4),(1e4,3e4),(3e4,1e5),(1e5,1e6)]:
    m=(N>=lo)&(N<hi)
    if m.sum()>2: print('  [%.0e,%.0e): n=%2d mean=%.3f p90=%.3f max=%.3f  frac>1=%.2f'%(lo,hi,m.sum(),c[m].mean(),np.quantile(c[m],.9),c[m].max(),(c[m]>1).mean()))
# explicit family probe: N=2p with p mod 3 classes and p in growing ranges
print('--- 2p loglog slope by p mod 3:')
for a in [1,2]:
    m2=np.array([is2[i] and int(round(N[i]/2))%3==a for i in range(len(N))])
    if m2.sum()>=6: print('  p=%d mod 3: n=%d slope=%+.3f mean=%.3f'%(a,m2.sum(),np.polyfit(np.log(N[m2]),np.log(c[m2]),1)[0],c[m2].mean()))
# save combined table
np.savetxt(os.path.join(ROOT,'h2','c','data','combined.csv'), np.column_stack([N,c,S,dt,om,sqfree,maxp]), delimiter=',', header='N,c,S,dt,omega,sqfree,maxp', comments='')
print('saved combined.csv')
