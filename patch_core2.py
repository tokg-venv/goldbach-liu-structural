
import re
p="ll_core.py"; s=open(p).read()

# --- replace D_N / D_N_grid with versions that honour (n,N)=1
old = s[s.index("def D_N_grid(w_arr):"):s.index("def K_N_beta(")]
new = '''def _rm_small_primes(w_arr, N):
    """subtract prime powers p|N (and p=2 when N is even) from the full D sum."""
    w_arr = np.atleast_1d(np.asarray(w_arr, dtype=np.complex128))
    out = np.zeros_like(w_arr)
    ps = [2]
    if N:
        n = int(N)
        for q in primes_upto(int(math.isqrt(n))+1):
            if n % q == 0:
                while n % q == 0: n //= q
                if q not in ps: ps.append(q)
        if n > 1 and n not in ps: ps.append(n)
    for q in ps:
        r = q**(-(1+w_arr))
        out += math.log(q)**2*r/(1-r)
    return out

def D_N_grid(w_arr, N=None):
    """D_N(w) = sum_{(n,N)=1} Lambda^2(n) n^{-1-w},  Re w > 0 (analytic continuation).
       D(w) = sum_m c_m Psi(m(1+w)),  c_m = sum_{l|m} mu(l) l;  p|N terms removed."""
    w_arr = np.atleast_1d(np.asarray(w_arr, dtype=np.complex128))
    out = np.zeros_like(w_arr)
    for m in range(1, len(C_COEFF)+1):
        c = C_COEFF[m-1]
        if c == 0: continue
        sv = m*(1+w_arr)
        if m == 1:
            out += c*np.array([_Psi_mp(mp.mpc(zz)) for zz in sv])
        else:
            out += c*_Psi_series(sv)
    return out - _rm_small_primes(w_arr, N)

def D_N(w, N=None):
    return complex(D_N_grid(np.array([complex(w)]), N)[0])

'''
s = s.replace(old, new)

# --- fix self test: paper D excludes p=2 for even N
old2 = """    PR = primes_upto(2_000_000); PRo = PR[PR > 2]; LP2 = np.log(PRo.astype(float))**2
    w = 2.0; r = PRo.astype(float)**(-(1+w))
    direct = float(np.sum(LP2*r/(1-r)))
    chk("D_N(2) vs direct", abs(D_N(2.0).real-direct)/direct, 2e-3)
    d = D_N(0.08).real; k = K_N_beta(0.04,0.04,SN,N).real"""
new2 = """    PR = primes_upto(2_000_000); PRo = PR[PR > 2]; LP2 = np.log(PRo.astype(float))**2
    w = 2.0; r = PRo.astype(float)**(-(1+w))
    direct = float(np.sum(LP2*r/(1-r)))          # p>2 only: matches (n,N)=1 for even N
    direct -= math.log(97.0)**2*97.0**(-(1+w))/(1-97.0**(-(1+w)))   # p=97 | N=194
    chk("D_N(2) vs direct", abs(D_N(2.0,N).real-direct)/direct, 2e-3)
    d = D_N(0.08, N).real; k = K_N_beta(0.04,0.04,SN,N).real"""
assert old2 in s
s = s.replace(old2, new2)
open(p,"w").write(s)
print("patched")
