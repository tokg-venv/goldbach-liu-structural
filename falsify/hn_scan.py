import sys, os, json
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb')); sys.path.insert(0, os.path.join(ROOT,'falsify'))
import numpy as np
from hnbound2 import analyze
if __name__ == '__main__':
    out=[]
    jobs = [(0.10,20.0,0.05),(0.08,20.0,0.04),(0.06,20.0,0.03),(0.04,20.0,0.02),
            (0.10,40.0,0.05),(0.10,20.0,0.025),(0.04,40.0,0.02)]
    for alpha,T,dt in jobs:
        r = analyze(alpha, T=T, dt=dt, niter=300)
        out.append(r)
        json.dump(out, open(os.path.join(ROOT,'falsify','hnbound2.json'),'w'), indent=1)
    print('DONE')