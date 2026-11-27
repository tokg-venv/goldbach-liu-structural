
import re
p = "ll_kernel.py"; s = open(p).read()

fast = '''
_PR2 = L.primes_upto(20000)
_LP2 = np.log(_PR2.astype(float))**2

def _psi1(w_arr):
    """Psi(1+w) = (log zeta)''(1+w) by finite differences of zeta (hurwitz, a=1)."""
    from ll_core import hurwitz
    out = np.zeros(len(w_arr), dtype=np.complex128)
    h = 1e-3
    for i, w in enumerate(w_arr):
        s = 1.0 + w
        z0 = complex(hurwitz(s, np.array([1.0]))[0])
        zp = complex(hurwitz(s+h, np.array([1.0]))[0])
        zm = complex(hurwitz(s-h, np.array([1.0]))[0])
        z1 = (zp-zm)/(2*h); z2 = (zp-2*z0+zm)/h**2
        out[i] = z2/z0 - (z1/z0)**2
    return out

def _psi_many(s_arr, sofar):
    """add sum over primes of log^2 p p^{-s}/(1-p^{-s})^2 (valid for Re s >= 2)."""
    s_arr = np.asarray(s_arr, dtype=np.complex128)
    out = np.zeros_like(s_arr)
    for i in range(0, len(s_arr), 128):
        ss = s_arr[i:i+128]
        acc = np.zeros(len(ss), dtype=np.complex128)
        for j in range(0, len(_PR2), 512):
            p = _PR2[j:j+512].astype(np.complex128)
            x = p[None, :]**(-ss[:, None])
            acc += (_LP2[j:j+512][None, :]*x/(1-x)**2).sum(axis=1)
        X = float(_PR2[-1])
        acc += X**(1-ss)*(np.log(X)/(ss-1) + 1/(ss-1)**2)
        out[i:i+128] = acc
    return out

def D_N_batch(w_arr, N=None, MMAX=12):
    w_arr = np.atleast_1d(np.asarray(w_arr, dtype=np.complex128))
    out = _psi1(w_arr)
    for m in range(2, MMAX+1):
        c = L.C_COEFF[m-1]
        if c == 0: continue
        out += c*_psi_many(m*(1+w_arr), None)
    ps = [2]
    if N:
        n = int(N)
        for q in L.primes_upto(int(np.sqrt(n))+1):
            if n % q == 0:
                while n % q == 0: n //= q
                if q not in ps: ps.append(q)
        if n > 1 and n not in ps: ps.append(n)
    for q in ps:
        r = q**(-(1+w_arr))
        out -= np.log(q)**2*r/(1-r)
    return out
'''
s = s.replace("def batch_logPN(w_arr, N):", fast + "\ndef batch_logPN(w_arr, N):")
# use the fast D and drop primes we don't need
s = s.replace("tabD[r] = L.D_N_grid(wv, N)", "tabD[r] = D_N_batch(wv, N)")
open(p,"w").write(s)
print("patched kernel")
