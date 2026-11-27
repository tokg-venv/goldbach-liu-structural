import sys, os, numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routea'))
from riesz import c_phi, G_arith, sigma_ser, Q_N, v_eval
for kind in ("sin4","sin6","sin8","sin12","bump"):
    c=c_phi(kind); G=G_arith(194,kind); S=sigma_ser(194); tgt=c*S-G
    q=Q_N(194,0.06,0.125,kind)
    dec=[abs(v_eval(np.array([0.06+1j*T]),194,0.06,0.125,kind,n=400)[0]) for T in (8,12,16,20,30)]
    print(f"{kind:6s} c_phi={c:.6f} cS={c*S:.6f} G={G:.3e} target={tgt:.8f} Q_N={q:.4f} |v(t)|={['%.2e'%x for x in dec]}")
