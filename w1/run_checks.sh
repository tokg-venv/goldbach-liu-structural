#!/bin/bash
# w1/run_checks.sh <shard 0|1> : T- and dt-convergence paired checks (prioritised: T20 first).
cd "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想" || exit 1
export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 NUMEXPR_NUM_THREADS=1
SH=$1
PY=./.venv/bin/python
$PY w1/scan_w1.py w1/targets_tcheck.txt w1/out/tcheck_T20_dt01.jsonl 20 0.1 $SH 2
$PY w1/scan_w1.py w1/targets_tcheck.txt w1/out/tcheck_T10_redone.jsonl 10 0.1 $SH 2
$PY w1/scan_w1.py w1/targets_dtcheck6.txt w1/out/dtcheck_dt01.jsonl 10 0.1 $SH 2
$PY w1/scan_w1.py w1/targets_dtcheck6.txt w1/out/dtcheck_dt02.jsonl 10 0.2 $SH 2
$PY w1/scan_w1.py w1/targets_dt005_3.txt w1/out/dtcheck_dt005.jsonl 10 0.05 $SH 2
echo CHECKS_SHARD_${SH}_DONE
