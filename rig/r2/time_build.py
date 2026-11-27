import sys, os, time
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for p in [ROOT, os.path.join(ROOT,'routeb'), os.path.join(ROOT,'certify'), os.path.join(ROOT,'rig','r'), os.path.join(ROOT,'rig','r2')]:
    sys.path.insert(0,p)
import toperator as TO, run_conv as RC
for T in (80.0,):
    t0=time.time(); op=TO.Op(N=194,alpha=0.06,beta=0.125,T=T,dt=0.05); print('Op ctor T=%g: %.1fs'%(T,time.time()-t0),flush=True)
    t0=time.time(); A=RC.A_matrix_fast(op); print('A fast  T=%g: %.1fs'%(T,time.time()-t0),flush=True)
