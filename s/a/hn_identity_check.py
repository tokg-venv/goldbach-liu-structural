import numpy as np, math, sys, os
ROOT = '/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想'
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'r','n'))
import ll_core as LC, ncore as NC
# ---------- (1) identity check via brute-force Lambda, u=1.2 ----------
N=194; nmax=3_000_000
Lam = np.zeros(nmax+1); pr = LC.primes_upto(nmax); lp = np.log(pr.astype(float))
for i in range(len(pr)):
    p = int(pr[i]); Lam[p::p] += lp[i]
nn = np.arange(1, nmax+1); logn = np.log(nn)
for sg,t in [(0.7,0.0),(0.7,2.0),(0.06,0.0),(0.125,0.0)]:
    s=complex(sg,t); u=0.5+s
    c = (nn%N==1).astype(float) - (nn%N==N-1).astype(float)
    ok = ((nn%2)==1)&((nn%97)!=0)
    val = np.sum(Lam[1:]*ok*c*np.exp(-u*logn))
    E = NC.g_paper_grid(N,np.array([s])).sum()
    print('IDENT s=%.3f%+.1fj  48*(A+-A-)[X=3e6]=%s  E=sum_chi g=%s  |diff|=%.3g' % (sg,t,48*val,E,abs(48*val-E)))
# ---------- (2) H_N structure for h_* at N=194 ----------
Z = np.load(os.path.join(ROOT,'rig','s3','op.npz')); A=Z['A']; dt=float(Z['dt']); ts=Z['ts']; M=len(ts)
h = A.sum(0); ha=h[:M]; hb=h[M:]
n2 = dt*np.sum(np.abs(h)**2); na_ = dt*np.sum(np.abs(ha)**2); nb_ = dt*np.sum(np.abs(hb)**2)
print('H_N: ||h||^2_L2(Gamma)=%.6g   alpha-line=%.6g  beta-line=%.6g  sum=%.6g' % (n2,na_,nb_,na_+nb_))
# interior lines: holomorphy (no poles) test
xs=[0.06,0.07625,0.0925,0.10875,0.125]; norms=[]
for x in xs:
    s = x + 1j*ts
    E = NC.g_paper_grid(194, s).sum(1)
    hx = E/(1.0+s)
    norms.append(float(dt*np.sum(np.abs(hx)**2)))
print('H_N interior-line norms x=%s -> %s' % (xs, ['%.6g'%v for v in norms]))
# Hardy compatibility on low frequencies
xi = 2*np.pi*np.fft.fftfreq(M, d=dt); Delta=0.125-0.06
Fa = dt*np.fft.fft(ha); Fb = dt*np.fft.fft(hb)
kc = np.abs(xi) <= 2.0/Delta
mask = (np.abs(Fa) > 1e-2*np.abs(Fa).max()) & kc
res = np.abs(Fb[mask]-np.exp(Delta*xi[mask])*Fa[mask])/np.maximum(np.abs(Fb[mask]),1e-300)
print('HARDY rel-resid max (|xi|<=2/Delta, %d modes)= %.3g ; median=%.3g' % (mask.sum(), res.max(), np.median(res)))
print('H_N via psi (low-pass |xi|<=1/Delta): %.6g' % ((1/(2*np.pi))*np.sum((np.abs(Fa[kc])**2)*(1+np.exp(2*Delta*xi[kc]))*(2*np.pi/(M*dt)))))
print('H_N via psi (all modes): %.6g' % ((1/(2*np.pi))*np.sum((np.abs(Fa)**2)*(1+np.exp(2*Delta*xi))*(2*np.pi/(M*dt)))))