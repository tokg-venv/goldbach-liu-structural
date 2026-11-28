# Formalization plan: three papers, one Lean project

This directory is the Lean side of the repository.  The objective is to
formalize, in order,

1. **Li--Liu**, *A conditional proof of the Goldbach conjecture*,
2. **Hexagon** (Y. Liu), the argument that refutes the spectral hypothesis (R),
3. **our note**, *Band-limited collapse and structural bounds for the residual
   operator* --- both its elementary layer (A-tier) and its analytic layer
   (B-tier), including the structure of the threshold Theta.

with every file checked by the Lean kernel, no `sorry`, no custom axioms, and
an adversarial review pass before delivery.

## Status (honest)

| Target | Component | Status |
|---|---|---|
| **our note** | A-tier: support ranges, finiteness of the shift range, threshold Theta, variational bound, linear-regime counting | **done** (124 declarations, 2024 lines) |
| our note | A-tier: asymptotic form of Proposition 3.5 | todo |
| our note | A-tier: Theorem 5.1 (compact self-adjoint spectral theorem, Sturm--Liouville Green kernel) | todo |
| our note | B-tier: Theorems 3.1, 3.2, 6.1, 7.1 | todo --- needs Hardy spaces, contour integration, Mellin inversion |
| **Hexagon** | H1: statements | todo |
| **Hexagon** | H2: the combinatorial core (orthogonality + support classification) | partial: the support classification is in `paper/` |
| **Li--Liu** | L1: the thirteen analytic propositions as stated hypotheses | todo |
| **Li--Liu** | L2--L4: Hardy space, contour/Mellin, operator realisation | todo --- Mathlib lacks the analysis |

Nothing is claimed that is not in the table.

## Layout

    paper/         our note's elementary layer (buildable now)
    paper/audit.lean    prints the axiom dependencies of each headline theorem
    audit.sh       integrity audit: rejects sorry / admit / custom axioms /
                   native_decide / unsafe, then prints axiom dependencies
    grh-lean/      third-party artifact (Alpoege + Claude), NOT committed;
                   used only as a Mathlib checkout and as the GRH reference

## Toolchain

Lean `v4.35.0`; Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`.
`paper/lakefile.toml` points at a local Mathlib; edit the `require` path.

## Integrity protocol

Two scripts, both machine-decidable:

- `./audit.sh` -- rejects sorry / admit / custom axioms / native_decide /
  unsafe, then prints the axiom dependencies of the headline theorems.
- `python3 audit_all.py` -- the same for *every* theorem and lemma in
  `paper/src`, with the declaration list extracted from the sources so
  nothing can be silently omitted.  Current output: no forbidden constructs,
  29 of 29 declarations audited, 0 with axioms beyond the three standard ones.

This is the machine-checkable form of "no logical fallacy, no kernel bypass".

## Integrity protocol (original note)

`./audit.sh` must print zeros for every forbidden construct and must print
`[propext, Classical.choice, Quot.sound]` for every headline theorem.  This
is the machine-checkable form of "no logical fallacy, no kernel bypass".
Current output: all five counters zero, all eight theorems on the three
standard axioms.

## Known limits of this plan

The analytic layer of all three papers rests on the same missing foundation:
Hardy spaces on vertical strips, contour integration with residues, Mellin
inversion, and the theory of `Lambda` in arithmetic progressions.  Mathlib
has none of these at the required level.  Building them is the real cost of
this objective, and the table above is meant to keep that cost visible
rather than hidden.
