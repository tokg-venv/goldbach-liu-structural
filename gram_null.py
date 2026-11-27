
import numpy as np, math
from gram_probe import char_matrix
from hurwitz import hurwitz, hurwitz_d

p=97
CHI, js = char_matrix(p); nch=len(js)
av=np.arange(1,p)/p
ts=np.arange(-30,30+1e-9,0.03)
sigs=(0.06,0.125)
# cache Z per s-point
Zs=[]; Zds=[]
for sig in sigs:
    for t in ts:
        s=complex(0.5+sig,t); Zs.append(hurwitz(s,av)); Zds.append(hurwitz_d(s,av))
Zs=np.array(Zs); Zds=np.array(Zds)   # (ns, p-1)

def gram(CH):
    U=np.zeros((CH.shape[0], Zs.shape[0]), dtype=complex)
    for c,(sig,t) in enumerate([(sg,t) for sg in sigs for t in ts]):
        s=complex(0.5+sig,t)
        L=(p**(-s))*(CH@Zs[c]); Lp=(p**(-s))*(CH@Zds[c])-math.log(p)*L
        U[:,c]=(Lp/L)/(1+s)
    G=(U*0.03)@U.conj().T
    ev=np.linalg.eigvalsh(G)[::-1].real
    return ev

ev = gram(CHI)
print("true chars : lmax/tr = %.4f  (1/nch=%.4f, 1/sqrt=%.4f)  lmax=%.1f"%(ev[0]/ev.sum(), 1/nch, 1/math.sqrt(nch), ev[0]))
rng=np.random.default_rng(0)
for trial in range(3):
    phases=np.exp(2j*np.pi*rng.random((nch,p-1)))
    evr=gram(phases)
    print("random #%d  : lmax/tr = %.4f  lmax=%.1f"%(trial, evr[0]/evr.sum(), evr[0]))
