"""w3/gen_t20.py -- select T=20 recheck targets: all N with rho(T=10) > threshold, tightest first.

Sources: u1 scan_2p_full + w1 scan_w1 + w3 scan files (+ lead's scan_t10_s*.jsonl).
Excludes N already rechecked at T=20 (u1 recheck files, w3 scan_t20 files).
Outputs: w3/targets_t20_<tag>.txt (sorted by rho descending) + w3/out/t20_selection.json
"""
import os, sys, json, glob, math
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
sys.path.insert(0, os.path.join(ROOT, "w3"))
import analyze as A

def load_all_t10():
    recs = {}
    for path in [os.path.join(ROOT, "u1", "out", "scan_2p_full.jsonl")] + \
                sorted(glob.glob(os.path.join(ROOT, "w1", "out", "scan_w1_s*.jsonl"))) + \
                sorted(glob.glob(os.path.join(ROOT, "w3", "out", "scan_t10_s*.jsonl"))) + \
                sorted(glob.glob(os.path.join(ROOT, "w3", "out", "w3scan_s*.jsonl"))) + \
                sorted(glob.glob(os.path.join(ROOT, "w3", "out", "other_s*.jsonl"))) + \
                sorted(glob.glob(os.path.join(ROOT, "w3", "out", "ms_s*.jsonl"))):
        for line in open(path):
            line = line.strip()
            if not line: continue
            try: r = json.loads(line)
            except Exception: continue
            N = int(r["N"])
            if not (A.N0 <= N <= A.N1): continue
            if N not in recs: recs[N] = A.derive(r)
    return recs

def load_t20_done():
    done = set()
    for path in [os.path.join(ROOT, "u1", "out", "recheck_T20_dt01.jsonl"),
                 os.path.join(ROOT, "u1", "out", "recheck_T20_dt005.jsonl")] + \
                sorted(glob.glob(os.path.join(ROOT, "w3", "out", "scan_t20_s*.jsonl"))):
        if not os.path.exists(path): continue
        for line in open(path):
            line = line.strip()
            if not line: continue
            try: done.add(int(json.loads(line)["N"]))
            except Exception: pass
    return done

def main():
    th = float(sys.argv[1]) if len(sys.argv) > 1 else 0.93
    recs = load_all_t10(); done = load_t20_done()
    sel = [d for N, d in recs.items() if d["rho"] > th and N not in done]
    sel.sort(key=lambda d: -d["rho"])
    with open(os.path.join(ROOT, "w3", "targets_t20.txt"), "w") as f:
        for d in sel: f.write("%d\n" % d["N"])
    byfam = {}
    for d in sel:
        g = "2p" if d["fam"] == "2p" else ("MinS_rest" if d["fam"] in ("2p^b", "2^a p", "2^a p^b") else "other")
        byfam.setdefault(g, []).append(d)
    info = dict(threshold=th, n_total_scanned=len(recs), n_t20_done=len(done),
                n_selected=len(sel),
                by_family={g: dict(n=len(v), n_rho_gt_1=sum(1 for d in v if d["rho"] > 1.0),
                                   max_rho=max(d["rho"] for d in v),
                                   min_rho=min(d["rho"] for d in v)) for g, v in byfam.items()},
                n_rho_gt_0985=sum(1 for d in sel if d["rho"] > 0.985),
                n_rho_gt_096=sum(1 for d in sel if d["rho"] > 0.96),
                n_rho_gt_093=sum(1 for d in sel if d["rho"] > 0.93))
    os.makedirs(os.path.join(ROOT, "w3", "out"), exist_ok=True)
    json.dump(info, open(os.path.join(ROOT, "w3", "out", "t20_selection.json"), "w"), indent=1)
    print(json.dumps(info, indent=1))

if __name__ == "__main__":
    main()
