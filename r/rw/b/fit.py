import mpmath
from mpmath import mp
mp.dps = 40

# reuse saved values by recomputing quickly? Instead import from omega.py as module
import importlib.util, sys
spec = importlib.util.spec_from_file_location("omega_mod", "r/rw/b/omega.py")
mod = importlib.util.module_from_spec(spec)
sys.modules["omega_mod"] = mod
# omega.py prints its table on import; suppress stdout
import io, contextlib
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    spec.loader.exec_module(mod)

omega = mod.omega
OM = mod.OMEGA_INF

us = [10,12,14,16,18,20,22,24,26,28]
data = []
for u in us:
    c = omega(mp.mpf(u)) - omega(mp.mpf(u)+1)
    data.append((u, float(abs(c))))
    print(u, mp.nstr(abs(c), 6))

# least squares log|c| = -kappa*u*log(u) + beta
import math
A = [[u*math.log(u), 1.0] for u,_ in data]
y = [math.log(v) for _,v in data]
n=len(A)
S11=sum(a[0]*a[0] for a in A); S12=sum(a[0] for a in A); S22=n
T1=sum(a[0]*yy for a,yy in zip(A,y)); T2=sum(y)
det = S11*S22-S12*S12
kappa = -(T1*S22-T2*S12)/det
beta  = -(-T1*S12+T2*S11)/det   # careful sign
# solve: A^T A [m,c] = A^T y ; we set y = -kappa*(u log u)+beta -> m=-kappa
m = (T1*S22-T2*S12)/det
bb = (S11*T2-S12*T1)/det
print()
print("fit log|c(u)| = m*u*log u + b :  m =", m, " b =", bb, " => kappa=", -m)
for u in [30,40,50,60,80,100,150,200,242,300]:
    est = math.exp(m*u*math.log(u)+bb)
    print(f"u={u:6d}  c_est~{est:.3e}   1/c_est~{1/est:.3e}   log(1/c)~{math.log(1/est):.1f}")
