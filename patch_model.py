
import re
p = "model.py"
s = open(p).read()
new_tail = '''def _tail_int(X, ex):
    """real integral int_X^inf u^{-ex}/log u du  (ex real >1)"""
    def f(u): return u**(-ex)/math.log(u)
    return si.quad(f, X, np.inf, limit=400, epsabs=1e-13, epsrel=1e-11)[0]

def _tail_logP(w, X):
    """sum_{p>X} log(1+p^{-w}/(p-2)); PNT density, split real/imag."""
    c, t = w.real, w.imag
    def parts(ex):
        # int_X^inf u^{-ex} e^{-i t log u}/log u du  with ex real
        def fr(u): return u**(-ex)*math.cos(t*math.log(u))/math.log(u)
        def fi(u): return -u**(-ex)*math.sin(t*math.log(u))/math.log(u)
        return (si.quad(fr, X, np.inf, limit=400, epsabs=1e-13, epsrel=1e-11)[0]
                + 1j*si.quad(fi, X, np.inf, limit=400, epsabs=1e-13, epsrel=1e-11)[0])
    return parts(1+c) - 0.5*parts(2+2*c)
'''
s = re.sub(r"def _tail_logP\(w, X\):[\s\S]*?return t1 - 0\.5\*t2\n", new_tail, s)
open(p,"w").write(s)
print("patched")
