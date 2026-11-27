
import sys, os, math, time
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT,"sprint","C")]:
    sys.path.insert(0, d)
import numpy as np
import scan2p as SC

def g_one(N, s, Nn, K=20):
    """paper g_chi(s) for all odd chi mod N with custom Hurwitz Nn (single s point)."""
    dims, shift, odd_mask, phiN = SC.char_data(N)
    a = np.ascontiguousarray(shift, dtype=np.float64)
    LOG = np.log(a[None,:] + np.arange(Nn, dtype=np.float64)[:,None])
    W = a + Nn; LW = np.log(W)
    KK = K; Wk = np.empty((KK, len(a)), dtype=np.float64)
    wi = 1.0/W; w2 = wi*wi; cur = wi.copy()
    for k in range(1, KK+1):
        Wk[k-1] = cur; cur = cur*w2
    u = 0.5 + s
    Z = np.zeros(W.shape[0], np.complex128); Zd = np.zeros(W.shape[0], np.complex128)
    for n0 in range(0, Nn, 8):
        L = LOG[n0:n0+8]
        E = np.exp(-u*L)
        Z += E.sum(axis=0); Zd -= (E*L).sum(axis=0)
    EW = np.exp(-u*LW)
    um1 = u-1.0
    Pk = W/um1 + 0.5
    Pp = -W/(um1*um1)
    pf = u; sd = 1.0/u
    for k in range(1, KK+1):
        if k > 1:
            pf = pf*(u+2*k-3)*(u+2*k-2); sd = sd + 1.0/(u+2*k-3) + 1.0/(u+2*k-2)
        Q = (SC._BK[k-1]*pf)*Wk[k-1]
        Pk = Pk + Q; Pp = Pp + (SC._BK[k-1]*pf*sd)*Wk[k-1]
    Z += EW*Pk; Zd += EW*(Pp - LW*Pk)
    phase = np.exp(2j*np.pi*np.arange(dims[0]//2)/dims[0]) if len(dims)==1 else None
    return SC._dft_odd_ratio(Z, Zd, dims, odd_mask, phase) - math.log(N)

N=90014
for s in [0.0876599317658372 + 0.0j, 0.0876599317658372+2.3j, 0.125+7.7j]:
    g64 = g_one(N, s, 64); g96 = g_one(N, s, 96); g128 = g_one(N, s, 128)
    d1 = np.abs(g64-g96).max(); d2=np.abs(g96-g128).max()
    rel = np.abs(g64-g96).max()/max(np.abs(g96).max(),1e-30)
    print("s=%s |g|max=%.3f |g64-g96|max=%.2e |g96-g128|max=%.2e rel=%.2e" % (s, np.abs(g96).max(), d1, d2, rel), flush=True)
# also check DFT path vs direct for N=90014 at one point (direct = same formula but per-point, so only checks rec/ifft)
s = 0.0876599 + 2.3j
dims, shift, odd_mask, phiN = SC.char_data(N)
LOG, W, LW, Wk = SC.make_hz(shift)
u=0.5+s
Z,Zd = SC.zeta_zd(u, LOG, W, LW, Wk)
phase = np.exp(2j*np.pi*np.arange(dims[0]//2)/dims[0])
g_fast = SC._dft_odd_ratio(Z,Zd,dims,odd_mask,phase) - math.log(N)
g_ref = g_one(N, s, 64)
print("rec/ifft vs formula max diff = %.2e" % np.abs(g_fast-g_ref).max())
# cancellation diagnostic: |S| vs sum |terms|
S = None
