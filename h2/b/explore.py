import numpy as np, math, os, json
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
z = np.load(os.path.join(ROOT,'s','b','data','N2986_aN_T10_dt0.1_pA_fft.npz'))
M = z['M']; n = M.shape[0]; nt = n//2
N = 2986; alpha = 1/math.log(N); beta = 0.125
print('M', M.shape, 'herm', np.abs(M-M.conj().T).max(), 'norm', np.abs(np.linalg.eigvalsh(M)).max())
ev, U = np.linalg.eigh(M)
idx = np.argsort(-np.abs(ev))[:8]
print('top |eig|', np.abs(ev[idx]))
xi0 = math.log(N/2); print('log(N/2)=',xi0,' log N=',math.log(N))
freq = np.fft.fftfreq(nt, d=0.1)*2*math.pi   # angular freq
print('freq grid: dxi=',freq[1],' max=',freq.max(), ' n pos=', (freq>0).sum())
def spec(v):
    a = np.fft.fft(v[:nt]); b = np.fft.fft(v[nt:])
    return np.abs(a)**2 + np.abs(b)**2
def frac(E, lo, hi):
    m = (np.abs(freq)>=lo)&(np.abs(freq)<hi)
    return E[m].sum()/E.sum()
for r,i in enumerate(idx):
    E = spec(U[:,i])
    print(f'k={r} eig={ev[i]:+.6f}  |xi|<log(N/2): {frac(E,0,xi0):.3f}  [xi0,xi0+2]: {frac(E,xi0,xi0+2):.3f}  >xi0: {frac(E,xi0,99):.3f}  <1: {frac(E,0,1):.3f}  mean|xi|: {(np.abs(freq)*E).sum()/E.sum():.2f}')
