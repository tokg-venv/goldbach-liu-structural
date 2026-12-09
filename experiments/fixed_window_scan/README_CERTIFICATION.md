# Reproducing the bump2 interval certificates

The certificate scripts in this directory need NumPy and python-flint.  The
committed data were produced with `python-flint==0.8.0`; on Python 3.15 the 0.9.0 abi3 wheel was also checked locally.

## Environment

Use Python 3.14 for the pinned 0.8.0 wheel.  On Python 3.15 the abi3 wheel of
`python-flint==0.9.0` is compatible:

```sh
python3.14 -m venv .venv
.venv/bin/python -m pip install -r experiments/fixed_window_scan/requirements.txt
.venv/bin/python -c 'import flint; print(flint.__version__)'
```

The repository-level `.venv` may use another Python version; do not put
`.venv` in git.  Each checkout should create its own environment.

## From-scratch symmetric-witness check

The symmetric-witness script reads two CSVs produced by
`certify_bump2_gap_pair.py`:
`bump2_gap_derivative_scores.csv` and
`bump2_gap_fixed_pair_channels.csv`.  To avoid overwriting committed data,
regenerate them in a temporary directory and point the witness script there:

```sh
OPENBLAS_NUM_THREADS=1 .venv/bin/python \
  experiments/fixed_window_scan/certify_bump2_gap_pair.py \
  --output-dir /tmp/bump2-gap-pair

OPENBLAS_NUM_THREADS=1 .venv/bin/python \
  experiments/fixed_window_scan/certify_bump2_symmetric_witness.py \
  --data-dir /tmp/bump2-gap-pair \
  --output /tmp/bump2-symmetric-witness.csv
```

The second command should report the same 13 rows and the same
`uniform_conversion_lo = 0.337507...` as the committed
`data/bump2_symmetric_witness.csv`.

The symmetric-witness script now accepts `--last-exponent`.  Extending to
j=13 (N=246005760) and j=14 (N=492011520) was run successfully; the extra rows
are in `data/bump2_symmetric_witness_extension.csv`.  The archived ratio
column is blank for those rows because the upstream gap-pair inputs stop at
j=12.  At j=14 the normalized witness is in
[1.3799e-6, 1.5175e-6].

## Other certificate scripts

```sh
OPENBLAS_NUM_THREADS=1 .venv/bin/python experiments/fixed_window_scan/certify_bump2_outer_gaps.py
OPENBLAS_NUM_THREADS=1 .venv/bin/python experiments/fixed_window_scan/certify_bump2_reverse_triangle.py
OPENBLAS_NUM_THREADS=1 .venv/bin/python experiments/fixed_window_scan/certify_bump2_outer_gaps.py --j 0 10 15 --output /tmp/bump2-outer.csv

The outer-gap j=0,10,15 run was checked against
`data/bump2_outer_gaps.csv`; all compared q_gap/q_incoming/q_fresh
endpoints agreed exactly.
OPENBLAS_NUM_THREADS=1 .venv/bin/python experiments/fixed_window_scan/certify_bump2_gap_pair.py
```

These scripts write their CSV outputs into `data/`; use `--output` or
`--output-dir` where the script exposes it if you want a side-by-side check.

## Scope

These are finite-modulus interval certificates.  They do not prove the
asymptotic statement \(S\).
