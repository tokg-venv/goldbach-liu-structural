
"""Independent check of the reduction  l_N(h_chi) = -P_chi ,  h_chi = g_chi/(1+s).
   l_N(h_chi) = (1/2 pi i) int_(sigma) N^s Phit(s) g_chi(s) ds   (Mellin inversion)
   P_chi       = sum_n Lambda(n) chi(n) / sqrt(n) * Phi(n/N)     (finite sum)
"""
import numpy as np, math
import ll_core as L
from scipy.integrate import quad

N = 194; p = 97; sigma = 0.08
phi = lambda u: math.sin(3*math.pi*u)**4 if 1/3 <= u <= 2/3 else 0.0
Phi = lambda u: math.sqrt(u)*phi(u)

# ---- arithmetic side: P_chi
M = 3*N
Lam = np.zeros(M+1)
PR = L.primes_upto(M)
for q in PR:
    pk = q; lq = math.log(q)
    while pk <= M:
        Lam[pk] = lq; pk *= q
CHI, js = L.char_table(p)
a = np.arange(1, p)
chiv = np.exp(2j*np.pi*np.outer(js, np.arange(p-1))*(1/(p-1)))  # not used
# chi(n) for n up to M: need chi(n mod p), with chi(0)=0
def chi_vals(j):
    g = L.primitive_root(p)
    logt = np.zeros(p, dtype=np.int64); x=1
    for k in range(p-1):
        logt[x]=k; x=(x*g)%p
    out = np.zeros(M+1, dtype=complex)
    for n in range(1, M+1):
        r = n % p
        out[n] = 0.0 if r == 0 else np.exp(2j*np.pi*j*logt[r]/(p-1))
    return out

def P_of_chi(j):
    cv = chi_vals(j)
    n = np.arange(1, M+1)
    w = np.array([Phi(x/N) for x in n])
    m = (w > 0) & (Lam > 0)
    return complex(np.sum(Lam[m]*cv[m]/np.sqrt(n[m].astype(float))*w[m]))

# ---- analytic side: contour integral
def Phit(s, npts=4000):
    us = np.linspace(1/3, 2/3, npts)
    f = np.array([phi(u)*u**(s-1/2) for u in us])
    return np.trapezoid(f, us)

def ell_of_chi(j, T=80.0, npts=4001):
    ts = np.linspace(-T, T, npts)
    tot = 0.0
    for t in ts:
        s = complex(sigma, t)
        # need g_chi(s) for a single character
        tot += (N**s)*Phit(s)*L.g_chi(s, p, CHI)[j]*1.0
    # g_chi returns array over js; index j
    return tot*(2*T/(npts-1))/(2*math.pi)

print("N=%d sigma=%.2f  phi=sin^4(3pi u)"%(N, sigma))
for idx in [0, 10, 23]:
    Pc = P_of_chi(js[idx])
    print("  chi_j idx=%2d : P_chi = %s"%(idx, np.format_float_scientific(Pc.real,4)+" %+.4ej"%Pc.imag))
