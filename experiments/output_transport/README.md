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

The overlap of the two single optimal vectors is 0.725-0.726.  Transported
leading subspaces are more stable: for k=2 the principal cosines have minimum
0.700 and mean 0.783; for k=3 minimum 0.690 and mean 0.809.  At k=5 the minimum
drops to about 0.05, so only the first two or three directions form a stable
common subspace.

## Interpretation

- The single optimal output vector is not independent between N=90014 and
  90026, but it is not identical either: about 75% of the normalized signal
  survives a cross-transport, and the vectors overlap at 0.725.
- This is better described as a common leading output subspace (first 2-3
  directions, 70%-81% principal cosines) with rotation inside it, rather than
  "x_N is strongly N-dependent".
- The fixed bump f in experiments/fixed_window is far weaker (0.25%-0.79% of
  s_A), so that bump is nearly orthogonal to the common leading subspace; it
  does not by itself establish strong N-dependence.
- Next: construct an explicit smooth window in the span of the transported
  top-2/top-3 output vectors, normalize it, and optimize g against it.  That
  would separate "shape of a common output window" from "rotation of the
  discrete optimal vector".

## Caveats

- The transport is a frequency shift followed by linear interpolation on the
  common T=20, dt=0.1 grid; it is a numerical approximation.
- The input subspace is A=2 and u-perp; the target's K pairing is imposed
  exactly as in the joint experiment.
- This is not a Lean proof.
