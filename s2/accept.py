
import sys, os, math, json
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0,ROOT+"/s2"); sys.path.insert(0,ROOT); sys.path.insert(0,ROOT+"/sprint/C")
import numpy as np
import ll_core as LC, spec
# delta_N(30030)
SN = LC.S_ser(30030)
delta = math.sqrt(SN/30030)*math.log(30030)**1.5
print("delta_30030 = %.16f  (target 0.4323102395875476)"%delta)
print("ALPHA(30030)=%.10f"% (1.0/math.log(30030)))
# six-point baseline from h9 npz
base = {2986:0.62103, 4006:0.55377, 10006:0.37165, 14002:0.33817, 22054:0.28433, 30030:0.34845}
print("\nsix-point baseline check (dt=0.1,T=10, h9 kernels):")
for N,v in base.items():
    fn=os.path.join(ROOT,"h9","data","kern_N%d_dt0.1_T10.npz"%N)
    z=np.load(fn); E=z["E"]; den=z["den"]; d={k:z[k] for k in z.files}
    M=0.1*E/den; ev=np.linalg.eigvalsh(0.5*(M+M.conj().T)); nrm=float(np.abs(ev).max())
    print("  N=%-6d ||T||=%.7f  baseline=%.7f  reldiff=%.2e"%(N,nrm,v,abs(nrm-v)/v))
