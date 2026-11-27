
"""rig/s3/analysis.py -- numerical screening of directions for <T h,h>/||h||^2 (paper caliber).
Reads rig/s3/op.npz (alpha=0.06, T=10, dt=0.03, N=194). Writes rig/s3/screen.json."""
import sys, os, json, math, time
import numpy as np
from scipy.linalg import eigh
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
OUT = os.path.join(ROOT,'rig','s3')
Z = np.load(os.path.join(OUT,'op.npz'))
MT, MP, MD, MK = Z['MT'], Z['MP'], Z['MD'], Z['MK']
A = Z['A']; ts = Z['ts']; dt = float(Z['dt']); alpha = float(Z['alpha'])
n = MT.shape[0]; M = len(ts)
print(f'n={n} M={M} dt={dt} alpha={alpha} t in [{ts[0]},{ts[-1]}]', flush=True)
res = {}

def ray(v):
    """Rayleigh quotient of T and the P,D,K decomposition; v any grid vector."""
    nv = float(np.vdot(v,v).real)
    return dict(ray=float(np.vdot(v,MT@v).real/nv), P=float(np.vdot(v,MP@v).real/nv),
                D=float(np.vdot(v,MD@v).real/nv), K=float(np.vdot(v,MK@v).real/nv),
                nrm2=nv, nrm=math.sqrt(nv))

# ---------- spectrum of T ----------
t0=time.time()
ev_top, V_top = eigh(MT, subset_by_index=[n-6,n-1])
ev_bot, V_bot = eigh(MT, subset_by_index=[0,2])
print(f'eigh {time.time()-t0:.1f}s  top={ev_top}  bot={ev_bot}', flush=True)
res['spec'] = dict(top=[float(x) for x in ev_top], bot=[float(x) for x in ev_bot])
res['normT_dense'] = float(max(abs(ev_top[-1]), abs(ev_bot[0])))
# part norms (top eigenvalue magnitudes)
for name, Mx in (('P',MP),('D',MD),('K',MK)):
    e = eigh(Mx, subset_by_index=[n-2,n-1], eigvals_only=True)
    res['spec']['top_'+name] = [float(x) for x in e]
    print(f'  top eig {name}: {e}', flush=True)

def freq_content(v):
    """energy-weighted |angular frequency| of a grid vector (FFT along t on each line)."""
    w = 2*np.pi*np.fft.fftfreq(M, dt)
    tot=0.0; m1=0.0; m2=0.0; hi=0.0
    for a in (0,1):
        va = v[a*M:(a+1)*M]
        F = np.fft.fft(va); e = np.abs(F)**2; s = e.sum()
        tot += s
        m1 += float((e*np.abs(w)).sum())/max(s,1e-300)*s
        m2 += float((e*w*w).sum())/max(s,1e-300)*s
        hi  += float(e[np.abs(w)>math.log(97.0)].sum())
    return dict(mean_abs_xi=m1/tot, rms_xi=math.sqrt(m2/tot), frac_hi=hi/tot,
                xi_peak=float(np.abs(w)[np.argmax(np.abs(np.fft.fft(v[0:M]))**2)]))

# ---------- (c) eigenvectors of T ----------
res['eigvecs']=[]
for j in range(6):
    v = V_top[:,j]
    d = ray(v); d.update(eig=float(ev_top[j]), freq=freq_content(v))
    res['eigvecs'].append(d)
    print(f"  eig{j}: lam={ev_top[j]:+.5f}  P={d['P']:.4f} D={d['D']:.4f} K={d['K']:+.3e}  "
          f"<|xi|>={d['freq']['mean_abs_xi']:.2f} rms={d['freq']['rms_xi']:.2f} hi_frac={d['freq']['frac_hi']:.3f}", flush=True)
np.save(os.path.join(OUT,'vtop.npy'), V_top[:,::-1])   # columns: top .. 6th

# ---------- (a) single character directions h = g_chi(s)/(1+s) ----------
res['chars']=[]
for c in range(A.shape[0]):
    v = A[c]
    d = ray(v); d['chi']=c; d['phase']=float(np.angle(np.vdot(v[0:M],v[M:2*M])))
    d['freq']=freq_content(v)
    res['chars'].append(d)
ch = res['chars']
order = np.argsort([-x['ray'] for x in ch])
print('\n== (a) single characters: top by Rayleigh ==', flush=True)
for j in list(order[:8]) + list(order[-3:]):
    d=ch[j]
    print(f"  chi={d['chi']:2d}  R={d['ray']:+.4f}  P={d['P']:.3f} D={d['D']:.3f} K={d['K']:+.2e} ||h||^2={d['nrm2']:.1f} <|xi|>={d['freq']['mean_abs_xi']:.2f}", flush=True)
rays=[d['ray'] for d in ch]
print(f'  character R: min={min(rays):+.4f} max={max(rays):+.4f} mean={np.mean(rays):+.4f} median={np.median(rays):+.4f}', flush=True)
res['char_stats']=dict(min=min(rays),max=max(rays),mean=float(np.mean(rays)),median=float(np.median(rays)))

# ---------- (b) modulated Gaussians ----------
xis=[0.0,1.0,2.0,3.0,4.0,4.57,5.0,5.5,6.0,7.0,8.0]
ws=[0.3,0.5,0.7,1.0,1.5,2.0,3.0]
res['gauss']=[]
best=None
print('\n== (b) modulated Gaussian scan: R=<T h,h>/||h||^2 ==', flush=True)
print('       '+''.join(f'  w={w:<5.2f}' for w in ws), flush=True)
for xi in xis:
    row=[]
    for w in ws:
        g = np.exp(-(ts/w)**2 + 1j*xi*ts)
        v = np.concatenate([g,g])
        d = ray(v); d.update(xi=xi,w=w); d['freq']=freq_content(v)
        res['gauss'].append(d); row.append(d['ray'])
        if best is None or d['ray']>best['ray']: best=d
    print(f'xi={xi:5.2f}  '+'  '.join(f'{r:+.3f} ' for r in row), flush=True)
print(f"  best modulated Gaussian: xi={best['xi']} w={best['w']} R={best['ray']:+.4f} "
      f"(P={best['P']:.3f} D={best['D']:.3f} K={best['K']:+.2e})", flush=True)
res['gauss_best']=best

# ---------- explicit ansatz from best eigenvector: Gaussian fit ----------
# overlap of top eigenvector with modulated Gaussians
vt = V_top[:,5]/np.linalg.norm(V_top[:,5])
ovl=[]
for xi in xis:
    for w in ws:
        g = np.exp(-(ts/w)**2 + 1j*xi*ts); v=np.concatenate([g,g])
        ovl.append((float(abs(np.vdot(v,vt))**2/(np.vdot(v,v).real*np.vdot(vt,vt).real)), xi, w))
ovl.sort(reverse=True)
res['overlap_top']=ovl[:6]
print('\n  best overlaps of top eigvec with modulated Gaussians:', ovl[:4], flush=True)

json.dump(res, open(os.path.join(OUT,'screen.json'),'w'), indent=1)
print('\nSAVED screen.json', flush=True)
