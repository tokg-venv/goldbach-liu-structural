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

## Other certificate scripts

```sh
OPENBLAS_NUM_THREADS=1 .venv/bin/python experiments/fixed_window_scan/certify_bump2_outer_gaps.py
OPENBLAS_NUM_THREADS=1 .venv/bin/python experiments/fixed_window_scan/certify_bump2_reverse_triangle.py
OPENBLAS_NUM_THREADS=1 .venv/bin/python experiments/fixed_window_scan/certify_bump2_gap_pair.py
```

These scripts write their CSV outputs into `data/`; use `--output` or
`--output-dir` where the script exposes it if you want a side-by-side check.

## Scope

These are finite-modulus interval certificates.  They do not prove the
asymptotic statement \(S\).
