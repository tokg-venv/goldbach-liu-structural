#!/bin/bash
# w3/run_scan_n.sh -- launch N shard workers of scan_w3.py, wait for all.
# Usage: run_scan_n.sh <targets> <outprefix> <T> <dt> <nshard> [maxpts]
cd "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想" || exit 1
export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export W3_FAST=1
TARGETS="$1"; PREFIX="$2"; T="$3"; DT="$4"; NSHARD="${5:-2}"; MAXPTS="${6:-0}"
pids=""
for s in $(seq 0 $((NSHARD-1))); do
  ./.venv/bin/python w3/scan_w3.py "$TARGETS" "${PREFIX}_s$s.jsonl" "$T" "$DT" "$s" "$NSHARD" "$MAXPTS" >> "${PREFIX}_s$s.log" 2>&1 &
  pids="$pids $!"
  sleep 12
done
for p in $pids; do wait $p; done
echo "W3_SCAN_N_WRAPPER_DONE"
