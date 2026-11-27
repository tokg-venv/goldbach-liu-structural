import sys, os, numpy as np, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
import ll_core as L, fastzeta as F
import mpmath as mp; mp.mp.dps = 25
def D_mixed(w, N, M=None):
    w = np.atleast_1d(np.asarray(w, np.complex128))
    if M is None: M = len(L.C_COEFF)
    out = F.Psi_arr(1+w).astype(np.complex128)
    for m in range(2, M+1):
        c = L.C_COEFF[m-1]
        if c: out = out + c*L._Psi_series(m*(1+w))
    # remove p|N etc
    return out - F._rm_small_primes(w, N)
w = np.array([0.16+0.5j, 0.08+3j, 0.25-1j, 0.12+0j, 0.2+20j])
print('D_mixed vs EM :', np.abs(D_mixed(w,194)-F.D_arr(w,194)))
print('D_mixed vs ll :', np.abs(D_mixed(w,194)-L.D_N_grid(w,194)))
t=time.time(); _=D_mixed(0.16+1j*np.linspace(-24,24,3001),194); print('D_mixed 3001 pts: %.2fs'%(time.time()-t))
T=8.0; Nt=401; t_,dt = None, None
ts=(np.arange(Nt)-(Nt-1)/2)*2*T/(Nt-1)
p=97; CHI,js=L.char_table(p)
t0=time.time()
for x in (0.06,0.125):
    for i,s in enumerate(x+1j*ts[:50]):
        L.g_chi(s,p,CHI)
print('g_chi per point: %.3f ms'%((time.time()-t0)/100*1e3))
