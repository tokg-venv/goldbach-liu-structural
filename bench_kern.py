
import time, numpy as np
t0=time.time(); import ll_core as L; print("import ll_core", round(time.time()-t0,2), flush=True)
import ll_kernel as K
w = 0.08+1j*np.arange(-40,40)*0.05
for name, fn in [("batch_logPN80", lambda: K.batch_logPN(w,194)),
                 ("psi1_80", lambda: K._psi1(w)),
                 ("psi_many80", lambda: K._psi_many(2*(1+w), None)),
                 ("D_batch80", lambda: K.D_N_batch(w,194))]:
    t0=time.time(); fn(); print(name, round(time.time()-t0,2), flush=True)
t0=time.time()
r = K.kernel_matrix(194, alpha=0.08, T=2.0, dt=0.05)
print("kernel small:", {k: (round(v,4) if isinstance(v,float) else v) for k,v in r.items() if k not in ("evT","ts","diagE")}, "time", round(time.time()-t0,2))
