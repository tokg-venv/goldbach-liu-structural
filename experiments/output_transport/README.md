# Cross-transport of the optimal output directions

Baseline: commit cfb862c.

Question: do the A=2, u-perp optimal output directions x_90014 and x_90026
depend strongly on N, or do they share a common leading component?

The experiment transports one modulus's x_N to the other in the common physical
coordinate u = e^{-tau}/N:

    tau_target = tau_source + log(N_source / N_target),

reconstructs the normalized profile in the target admissible basis, fixes it as
the output, and re-optimizes the input in A=2 with the target's own zero-K
constraint.  Diagonal entries are each modulus's own x_N.

Run:

    .venv/bin/python experiments/output_transport/output_transport.py

## Result (all values normalized by S(N))

| target N | source of x | overlap with own x | value with K=0 | own value | ratio |
|---:|---:|---:|---:|---:|---:|
| 90014 | 90014 | 1.000000 | 0.147769 | 0.147769 | 1.0000 |
| 90014 | 90026 | 0.726201 | 0.111418 | 0.147769 | 0.7540 |
| 90026 | 90014 | 0.725057 | 0.103936 | 0.138696 | 0.7494 |
| 90026 | 90026 | 1.000000 | 0.138696 | 0.138696 | 1.0000 |

Exact K-elimination retention is 0.988-0.998, so the zero-K constraint is not
what causes the 25% loss.

Endpoint check: the frequency shift is only about 0.00085 grid spacings, but one
target endpoint can still leave the source range.  The script records that
loss and repeats the transport with one zero sample added at each source end.

| target | source | dropped endpoint modes | profile difference | padded ratio |
|---:|---:|---:|---:|---:|
| 90014 | 90026 | 1 | 0.03123 | 0.75403 |
| 90026 | 90014 | 1 | 0.00144 | 0.74939 |

The padded ratios are essentially unchanged, so the 25% loss is not an endpoint
truncation artefact.

The overlap of the two single optimal vectors is 0.725-0.726.  Transported
leading subspaces: for k=2 the principal cosines have minimum 0.700 and mean
0.783; for k=3 minimum 0.690 and mean 0.809.  A top-3 minimum cosine of 0.690
corresponds to about 46 degrees, so the two three-dimensional spaces have only
partial overlap.  At k=5 the minimum drops to about 0.05.

## Interpretation

- The single optimal output vector is not independent between N=90014 and
  90026, but it is not identical either: about 75% of the normalized signal
  survives a cross-transport, and the vectors overlap at 0.725.
- The leading output spaces have partial overlap.  "Rotation inside one common
  subspace" is a hypothesis suggested by the first 2-3 directions, not
  something established by two adjacent moduli; the top-3 maximum principal
  angle is about 46 degrees.
- The direct bump measurement is in experiments/smooth_window: the old bump
  has projection only 0.071-0.079 on the first three output directions, so it
  is nearly orthogonal.  A fitted smooth real f raises this to 0.12-0.19 and
  the zero-K ratio to 17.8% on the training moduli and 24.8% on 40022, still
  well below 75%.
- Next: enlarge the real smooth window family (or allow support up to 1/2 and
  implement the multi-shift Green formula).  The gap is a property of the small
  real bump basis used so far, not a no-go theorem for all smooth windows.

## Caveats

- The transport is a frequency shift followed by linear interpolation on the
  common T=20, dt=0.1 grid; it is a numerical approximation.
- The input subspace is A=2 and u-perp; the target's K pairing is imposed
  exactly as in the joint experiment.
- This is not a Lean proof.
