
import re
p="ll_core.py"; s=open(p).read()
old = """def _Psi_series(s_arr):
    s_arr = np.atleast_1d(np.asarray(s_arr, dtype=np.complex128))
    out = np.zeros_like(s_arr)
    for i in range(0, len(_PR_SMALL), 2000):"""
new = """def _Psi_series(s_arr):
    s_arr = np.atleast_1d(np.asarray(s_arr, dtype=np.complex128))
    out = np.zeros_like(s_arr)
    # for large Re s only the first two primes matter (2^{-s}, 3^{-s}); avoid under/overflow
    big = s_arr.real > 30
    if np.any(big):
        sb = s_arr[big]
        out[big] = 0.4804530139182014*2.0**(-sb)*0 + np.log(2.0)**2*2.0**(-sb) + np.log(3.0)**2*3.0**(-sb)
        s_arr = s_arr.copy(); s_arr[big] = 1000.0
    for i in range(0, len(_PR_SMALL), 2000):"""
assert old in s
s = s.replace(old, new)
old2 = """    X = float(_PR_SMALL[-1])
    for k in range(len(s_arr)):
        s = s_arr[k]
        out[k] += X**(1-s)*(math.log(X)/(s-1) + 1/(s-1)**2)
    return out"""
new2 = """    X = float(_PR_SMALL[-1])
    for k in range(len(s_arr)):
        s = s_arr[k]
        if s.real < 30:
            out[k] += X**(1-s)*(math.log(X)/(s-1) + 1/(s-1)**2)
    return out"""
assert old2 in s
s = s.replace(old2, new2)
open(p,"w").write(s)
print("patched ll_core.py")
