"""h7/aggregate.py -- 汇总 h7/scan2_*.json -> 表."""
import json, glob, math
rows=[]
for f in glob.glob('h7/scan2_*.json'):
    d=json.load(open(f)); rows.append(d)
rows.sort(key=lambda r:(r['N'],r['bg'],r['bf']))
Tn={2986:0.621032,4006:0.553771,10006:0.371648,14002:0.338172,22054:0.284334,30030:0.348450,40026:0.241971,60060:0.198000}
print("N      bf      bg     Kmax  delta       Q          Q/delta   ||T||(六点)  Q/||T||   arith     model  ng    coarse fine ngq secs")
for r in rows:
    Tn_=Tn.get(r['N'])
    qt=(r['Q']/Tn_ if Tn_ else float('nan'))
    print("%6d %.5f %7.3f %4d %.8f %.8f %.6f  %s  %.4f  %.4f %+.4f %6d %5d %5d %d %5.1f"%(
        r['N'],r['bf'],r['bg'],r['Kmax'],r['delta'],r['Q'],r['Q_over_delta'],
        ("%.6f"%Tn_ if Tn_ else "   -   "),qt,r['arith'],r['model'],r['ng'],r['coarse'],r['fine'],r['ngq'],r['secs']))
