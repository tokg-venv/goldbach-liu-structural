import json, glob, os, collections
import numpy as np
ROOT='/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想'
new=[]
for f in glob.glob(os.path.join(ROOT,'h2','c','data','scan_S*.jsonl')):
    for line in open(f):
        try: new.append(json.loads(line))
        except Exception: pass
byd={}
for r in new: byd[r['N']]=r
new=sorted(byd.values(), key=lambda r:r['N'])
print('nn',len(new))
def sub(lo,hi,mode='all'):
    rs=[r for r in new if lo<=r['N']<hi]
    if mode=='2p': rs=[r for r in rs if abs(r['S']-1.3204)<0.004]
    return rs
for lo,hi,tag in [(6000,6300,'W6000'),(20000,20200,'W20000'),(50000,50100,'W50000'),(0,1e9,'ALL')]:
    for mode in ['2p','all']:
        rs=sub(lo,hi,mode)
        if len(rs)<8: continue
        c=np.array([r['c'] for r in rs]); nT=np.array([r['norm'] for r in rs])
        trP=np.array([r['trP'] for r in rs]); nP=np.array([r['nP'] for r in rs])
        gm=np.array([r['g2mean'] for r in rs]); gmq=np.array([r['g2q99'] for r in rs]); gmx=np.array([r['g2max'] for r in rs])
        def rr(x,y):
            if np.std(np.log(np.abs(x)))<1e-15: return float('nan')
            return float(np.corrcoef(np.log(x),np.log(y))[0,1])
        print('%s %s n=%3d: corr(log nT, log trP)=%+.3f  log nP=%+.3f  g2mean=%+.3f  g2q99=%+.3f  g2max=%+.3f'%(tag,mode,len(rs),rr(trP,nT),rr(nP,nT),rr(gm,nT),rr(gmq,nT),rr(gmx,nT)))
        if mode=='2p':
            print('        trP: %.4g..%.4g (rel range %.2f%%) | nT: %.3f..%.3f | c std=%.4f'%(trP.min(),trP.max(),100*(trP.max()/trP.min()-1),nT.min(),nT.max(),c.std()))
# global: trP smooth trend with N?
rs=[r for r in new if abs(r['S']-1.3204)<0.004]
N=np.array([r['N'] for r in rs]); trP=np.array([r['trP'] for r in rs]); nT=np.array([r['norm'] for r in rs])
print('2p all n=%d corr(logN, log trP)=%+.3f corr(logN, log nT)=%+.3f'%(len(rs),float(np.corrcoef(np.log(N),np.log(trP))[0,1]),float(np.corrcoef(np.log(N),np.log(nT))[0,1])))
# fit nT ~ trP^a * N^b
A=np.column_stack([np.ones(len(nT)),np.log(trP),np.log(N)])
coef,_,_,_=np.linalg.lstsq(A,np.log(nT),rcond=None)
pred=A@coef
print('log nT = %.2f + %.2f log trP + %.2f log N ; R2=%.3f  (2p only)'%(coef[0],coef[1],coef[2],1-np.var(np.log(nT)-pred)/np.var(np.log(nT))))
# pair 90014 vs 90026 details
for r in new:
    if r['N'] in (74986,90014,90026,114994): print('N=%d c=%.4f nT=%.4f nP=%.2f nDK=%.2f nK=%.2f trP=%.5g g2mean=%.4f g2q99=%.4f'%(r['N'],r['c'],r['norm'],r['nP'],r['nDK'],r['nK'],r['trP'],r['g2mean'],r['g2q99']))
