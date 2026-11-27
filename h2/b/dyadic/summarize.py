"""h2/b/dyadic/summarize.py -- zone aggregates for the dyadic lag profile."""
import json, os, glob, math
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data')


def get(tag):
    return json.load(open(os.path.join(D, 'prof_' + tag + '.json')))


def zones(rows):
    def agg(sel):
        out = dict(IP=0.0, ID=0.0, IK=0.0, CPD=0.0, CPK=0.0, CDK=0.0, IE=0.0)
        for r in rows:
            if sel(r):
                for k in out:
                    out[k] += r[k]
        out['IR1'] = out['IP'] + out['ID'] - out['CPD']
        return out
    return dict(
        near=agg(lambda r: r['hi'] is not None and r['hi'] <= 0.8),
        target=agg(lambda r: r['lo'] >= 0.8 and r['hi'] is not None and r['hi'] <= 6.4),
        far=agg(lambda r: (r['hi'] is None) or (r['hi'] > 6.4)),
    )


for tag in ['N2986_T10_dt0.1', 'N4006_T10_dt0.1', 'N10006_T10_dt0.1', 'N2986_T20_dt0.1']:
    d = get(tag)
    print('===', tag, 'N=', d['N'], 'T=', d['T'], 'IE=', round(d['totals']['IE'], 4))
    z = zones(d['rows'])
    IE = d['totals']['IE']
    for nm in ('near', 'target', 'far'):
        a = z[nm]; floor = a['IP'] + a['ID'] + a['IK']
        print(f"  {nm:6s}: share_IE={a['IE']/IE:6.3f}  IP={a['IP']:8.3f} ID={a['ID']:8.3f} IK={a['IK']:8.3f} "
              f"CPD={a['CPD']:8.3f} CPK={a['CPK']:8.3f} IE={a['IE']:8.4f}  IE/IP={a['IE']/a['IP'] if a['IP'] else 0:5.3f} "
              f"IE/floor={a['IE']/floor if floor else 0:6.4f}")
