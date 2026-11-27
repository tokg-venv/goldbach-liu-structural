"""n0/screen.py -- Step 1 筛点: 295 点扫描中 N>e^10 的 c̄ 排名 + 过线所需捕获率.
c̄ 用 h7 修正版 delta_N 重算 (h2/c 的 S 已核对与修正公式一致).
输出: n0/screen.json (每点: c_max, c_min, dt_of_cmax, 1/c_max, 1/c_min, S, delta)
"""
import csv, math, json, sys
sys.path.insert(0,'h7')
exec(open('h7/lib2.py').read())

E10 = math.exp(10.0)
rows=list(csv.DictReader(open('h2/c/data/combined.csv')))
recs={}
for r in rows:
    N=int(float(r['N']))
    if N<=E10: continue
    c0=float(r['c']); S=float(r['S']); dt=float(r['dt'])
    dlt=float(r['delta']) if 'delta' in r else math.sqrt(S/N)*math.log(N)**1.5
    norm=c0*dlt
    d_corr=delta_N(N); cc=norm/d_corr
    z=recs.get(N)
    if z is None:
        z=recs[N]=dict(N=N,S_csv=S,S_corr=S_sing(N),delta=d_corr,c_all=[],dt_all=[])
    z['c_all'].append(cc); z['dt_all'].append(dt)
out=[]
for N,z in recs.items():
    i=max(range(len(z['c_all'])),key=lambda j:z['c_all'][j])
    out.append(dict(N=N, c=z['c_all'][i], dt=z['dt_all'][i], c_min=min(z['c_all']),
                    dt_all=z['dt_all'], S_csv=z['S_csv'], S_corr=z['S_corr'],
                    delta=z['delta'], need=1.0/z['c_all'][i], need_min=1.0/min(z['c_all'])))
out.sort(key=lambda z:-z['c'])
json.dump(dict(n=len(out),E10=E10,points=out),open('n0/screen.json','w'),indent=1)
print('N>e^10: %d 点'%len(out))
print('%8s %8s %8s %7s %7s %9s %9s'%('N','c_max','c_min','1/cmx','1/cmn','S_csv','S_corr'))
for z in out[:20]:
    print('%8d %8.4f %8.4f %7.4f %7.4f %9.5f %9.5f'%(z['N'],z['c'],z['c_min'],z['need'],z['need_min'],z['S_csv'],z['S_corr']))
