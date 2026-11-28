# Adversarial verification of the Lean formalization

This file records the adversarial pass required before delivery: for every
module, what the Lean statements assert, what the paper asserts, and whether
they agree.  Two kinds of failure were looked for:

1. **Kernel bypass** -- a statement proved through `sorry`, a custom `axiom`,
   `native_decide` or `unsafe`.  Checked mechanically by `audit_all.py`.
2. **Unfaithful statement** -- a theorem that is true in Lean but weaker (or
   different) from the paper claim it is supposed to formalize.  Checked by
   hand, module by module, against `docs/paper/main.tex`.

The first kind is decidable and the second is not, so the second is the one
that actually needed doing.

## Mechanical audit

    python3 audit_all.py

prints, for every theorem and lemma extracted from the sources:

    --- forbidden constructs ---
      none
    --- axiom dependencies ---
      theorems/lemmas audited: 67 (of 67 in source)
      with unexpected axioms:  0
    AUDIT PASSED

The declaration list is extracted from the files rather than typed, so no
declaration can be silently omitted.  Every audited theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`.

## Faithfulness review

| Module | Paper object | Verdict |
|---|---|---|
| `Paper.lean` | support ranges and the finite shift range (Remark 6.2); threshold Theta (section 9.7); (R) implies (S); Theta >= 2/sqrt 3 on the admissible range | faithful |
| `Orthogonality.lean` | the odd-character orthogonality of Li--Liu (first step of Theorem 3.1) | faithful: the projector 1 - chi(-1) is 2 on odd characters and 0 on even ones, and the sum is over all characters modulo N |
| `LiLiu.lean` | GRH(N) | faithful: stated with Mathlib DirichletCharacter.LFunction, modules N, all characters |
| `Collapse.lean` | the band-limited collapse (arithmetic core of Theorem 3.1) | faithful |
| `Identity.lean` | the arithmetic side of Theorem 6.1 | **corrected this round** -- originally omitted the coprimality (m,N)=1 and the truncation m < b_f N |
| `Poisson.lean` | Proposition 4.2 at L = 0; the B_m constant | faithful |
| `Critical.lean` | section 9.7 in full: c <= Theta(t^2) iff t <= t_max(c) | faithful, and it is the *corrected* t_max (branch point 2/sqrt 3) |
| `Hexagon.lean` | the singular series and Theorem 6.1 as a proposition | definitions faithful; `MatrixElementIdentity` is a stated target, not a theorem |
| `Contour.lean` | the kernel n^{-s}/(1+s), the functional H(n), its bound | faithful: the inner product convention was checked (Mathlib: inner x y = y * conj x), so the pairing is integral of conj(h) times the kernel, as in the paper |
| `QuadForm.lean` | the quadratic form of T_N and its collapse | **corrected this round** -- the character factor must vanish on non-units |
| `Quant.lean` | B_m and the pair count of Proposition 3.5 | faithful; the count uses a natural truncation X in place of the real bound exp(Xi), which is the only integer/real slack |

## Corrections found by this pass

### In the Lean code (2)

1. `lambdaSum` summed over all `m` in `[1, N-1]`; the paper sums over
   `(m, N) = 1` with `m < b_f N`.  Fixed by adding the coprimality filter
   and an explicit truncation parameter.
2. `charFactorNat` was the difference of the two congruence indicators with
   no coprimality, so the quadratic form picked up terms with `(mn, N) > 1`
   that the paper does not have.  Fixed by gating on `Nat.Coprime (m*n) N`.

**Both errors made the Lean statement weaker than the paper, not false.**
A weaker statement is still not a formalization of the paper, which is why
this pass matters.

### In the paper (documented separately in docs/README.md)

Twenty-five errors were found and corrected during the earlier numerical and
textual verification; three of them concern section 9.7 directly: the branch
point of `t_max` (should be `2/sqrt 3`, not `1`), the median of
`h_loglog/h_crit` (0.842, not 0.828), and the claim in section 8 that all
sampled values with `N > e^10` satisfy the hypothesis, which contradicted
section 9.7 of the same paper and the data.

## What is NOT formalized, and why

The analytic layer of all three papers rests on the same missing foundation:
the realisation of `T_N` as an operator on the Hardy space of the strip,
its reproducing kernel, and the contour shifts that need `GRH`.  Mathlib has
neither the Hardy space nor the contour integration at the required level.
Building them is the real remaining cost, and no theorem in this directory
pretends otherwise.

Specifically: `MatrixElementIdentity` in `Hexagon.lean` is a *definition of
the target*, not a proved theorem.  `quadForm_diagonal` is a theorem about
the arithmetic side only; identifying that side with the operator quadratic
form is the unformalized part.
