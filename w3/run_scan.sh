#!/bin/bash
# w3/run_scan.sh -- launch 2 scan workers (shards of targets file) under one wrapper, then wait.
# Usage: run_scan.sh <targets> <outprefix> <T> <dt> [nshard] [maxpts] [tag]
cd "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想" || exit 1
export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export W3_FAST=1
TARGETS="$1"; PREFIX="$2"; T="$3"; DT="$4"; NSHARD="${5:-2}"; MAXPTS="${6:-0}"
./.venv/bin/python w3/scan_w3.py "$TARGETS" "${PREFIX}_s0.jsonl" "$T" "$DT" 0 "$NSHARD" "$MAXPTS" >> "${PREFIX}_s0.log" 2>&1 &
P0=$!
sleep 20
./.venv/bin/python w3/scan_w3.py "$TARGETS" "${PREFIX}_s1.jsonl" "$T" "$DT" 1 "$NSHARD" "$MAXPTS" >> "${PREFIX}_s1.log" 2>&1 &
P1=$!
wait $P0 $P1
echo "W3_SCAN_WRAPPER_DONE"
