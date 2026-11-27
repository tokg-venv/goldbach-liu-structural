
# atk/b/dftbound.py -- rigorous Toeplitz-DFT (circulant embedding) bounds for the D and K forms.
import sys, os, math, json
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb')); sys.path.insert(0, os.path.join(ROOT,'audit','a'))
import ll_core as lc, num_core as nc
from toperator import X1
OUT = os.path.join(ROOT,'atk','b')

Z = np.load(os.path.join(ROOT,'rig','s3','op.npz'))
MT, MP, MD, MK, A = Z['MT'], Z['MP'], Z['MD'], Z['MK'], Z['A']
ts = Z['ts']; dt=float(Z['dt']); alpha=float(Z['alpha']); beta=0.125
M = len(ts); n=2*M
h = A[32]; nv=float(np.vdot(h,h).real)
print('M=',M,'dt=',dt,'nv=',nv, flush=True)
s = np.concatenate([alpha+1j*ts, beta+1j*ts])
d = 1.0/(1.0+s); X1s = X1(s)
sig = np.array([alpha,beta])

# build lag vectors of the full symbol for each block (length 2M-1), then DFT-bound
# D: T_kl = DN(rho + i(t_k-t_l)); K: T_kl = Ksym = SN*(pi/N)^rho PN(rho+i tau) zeta(1-rho-i tau)
SN = lc.S_ser(194)
lags = np.arange(-(M-1), M)
NN=194; PNX=3.0e5
def cvec_D(rho):
    w = rho + 1j*lags*dt
    return nc.D_batch(w, NN)
def cvec_K(rho):
    w = rho + 1j*lags*dt
    PN = np.exp(nc.logPN_batch(w, NN, X=PNX))
    z,_,_ = nc.zeta_derivs(1.0-w)
    return SN*np.exp(w*math.log(math.pi/NN))*PN*z

def circ_max(c):
    # circulant embedding: L >= 2M-1 ; eigenvalues = DFT of c padded, with index mapping lags -> m mod L
    L = 1
    while L < 2*M-1: L*=2
    v = np.zeros(L, dtype=np.complex128)
    mid = M-1
    v[0:L] = 0
    # lag 0 -> m=0 ; lag +m -> m=m ; lag -m -> m=L-m
    v[0] = c[mid]
    for m in range(1,M):
        v[m] = c[mid+m]
        v[L-m] = c[mid-m]
    return float(np.abs(np.fft.fft(v)).max())

lh = [h[:M], h[M:]]
uD = [np.conj(lh[a])*d[a*M:(a+1)*M] for a in range(2)]
vD = [lh[b]*np.conj(d[b*M:(b+1)*M]) for b in range(2)]
norms = [float(np.linalg.norm(uD[a])) for a in range(2)]
print('||uD_a|| =', norms, flush=True)
rhos = {(0,0):2*alpha,(0,1):alpha+beta,(1,0):alpha+beta,(1,1):2*beta}
boundD=0.0; detail={}
for (a,b),rho in rhos.items():
    cm = circ_max(cvec_D(rho))
    bl = cm*norms[a]*norms[b]
    boundD += bl
    detail['D_%d%d'%(a,b)]=dict(rho=rho, maxeig=cm, block=bl)
print('D_norm exact = %.6f ; DFT bound = %.6f'%(np.vdot(h,MD@h).real/nv, dt*boundD/nv), flush=True)
# K
uK = [np.conj(lh[a])*d[a*M:(a+1)*M]*X1s[a*M:(a+1)*M] for a in range(2)]
vK = [lh[b]*np.conj(d[b*M:(b+1)*M])*np.conj(X1s[b*M:(b+1)*M]) for b in range(2)]
nK = [float(np.linalg.norm(uK[a])) for a in range(2)]
print('||uK_a|| =', nK, flush=True)
boundK=0.0
for (a,b),rho in rhos.items():
    cm = circ_max(cvec_K(rho))
    bl = cm*nK[a]*nK[b]
    boundK += bl
    detail['K_%d%d'%(a,b)]=dict(rho=rho, maxeig=cm, block=bl)
print('K_norm exact = %.6f ; DFT bound = %.6f'%(np.vdot(h,MK@h).real/nv, dt*boundK/nv), flush=True)
kk = np.vdot(h,MK@h).real/nv
print('exact D-block per-block Rayleigh (unnormalized by dt):', flush=True)
json.dump(detail, open(os.path.join(OUT,'dftbound.json'),'w'), indent=1)
print(json.dumps(detail, indent=1)[:2000])
