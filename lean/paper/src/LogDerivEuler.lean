import Operator
import Mathlib

/-!
# The Euler-product expansion of `L'/L` (Theorem 3.1, first ingredient)

`Operator.lean` records the identity

  `-(L'/L)(s, χ) = Σ_n Λ(n) χ(n) n^{-s}`   for `Re s > 1`

as the proposition `LogDerivEulerExpansion`, but does not prove it.  This
module proves it.  Nothing here uses GRH: the identity is the standard
Euler-product expansion in the half-plane of absolute convergence, and it is
exactly the input that the contour shift of Theorem 3.1 starts from.

Mathlib already has the two halves of the argument:

* `DirichletCharacter.LSeries_eq_exp_LSeries` presents `L(s, χ)` as the
  exponential of the Dirichlet series of `χ(n) Λ(n) / log n`;
* `DirichletCharacter.LSeries_twist_vonMangoldt_eq` differentiates that
  presentation and identifies `L(χ · Λ)` with `-L'/L`.

The only work here is bookkeeping: replacing `LFunction` by `LSeries` on
`Re s > 1`, and rewriting the pointwise product `χ(n) * Λ(n)` as `Λ(n) * χ(n)`.

We also record the two immediate corollaries used downstream: the expansion
at `s = 1/2 + w` (which is the shape in which `g_chi` appears), and the fact
that the series is absolutely summable.
-/

open ArithmeticFunction
open scoped BigOperators

namespace BandCollapse

/-- **The Euler-product expansion of the logarithmic derivative.**

For `Re s > 1`,
`logDeriv (L(·, χ)) s = -∑_n Λ(n) χ(n) n^{-s}`.

This is the proposition `LogDerivEulerExpansion` of `Operator.lean`, now proved. -/
theorem logDerivEulerExpansion {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    LogDerivEulerExpansion N χ := by
  intro s hs
  have hval := DirichletCharacter.LFunction_eq_LSeries χ hs
  have hder := DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs
  have htwist := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [logDeriv_apply, hval, hder]
  -- `htwist` identifies `L(χ·Λ)` with `-L'/L`; solve for `L'/L`.
  have hratio :
      deriv (LSeries (fun n : ℕ => χ (n : ZMod N))) s
          / LSeries (fun n : ℕ => χ (n : ZMod N)) s
        = - LSeries ((fun n : ℕ => χ (n : ZMod N)) * fun n : ℕ => (vonMangoldt n : ℂ)) s := by
    rw [htwist]
    ring
  rw [hratio]
  congr 1
  rw [LSeries_def₀]
  · refine tsum_congr fun n => ?_
    simp only [Pi.mul_apply]
    ring
  · simp

/-- **The same expansion at `1/2 + w`**, i.e. the form in which `g_chi` is
defined: for `Re w > 1/2`,
`g_chi(w) = -∑_n Λ(n) χ(n) n^{-(1/2+w)}`. -/
theorem gchi_eq_neg_tsum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {w : ℂ}
    (hw : 1 / 2 < w.re) :
    gchi N χ w
      = -∑' n : ℕ, (vonMangoldt n : ℂ) * (χ (n : ZMod N)) / (n : ℂ) ^ (1 / 2 + w) := by
  have hs : (1 : ℂ).re < (1 / 2 + w).re := by
    have hre : (1 / 2 + w).re = 1 / 2 + w.re := by simp
    rw [hre]
    norm_num
    linarith
  have h := logDerivEulerExpansion (N := N) χ (1 / 2 + w) hs
  simpa [gchi] using h

/-- **Absolute summability of the expansion.**  For `Re s > 1` the series
`∑ Λ(n) χ(n) n^{-s}` converges absolutely.  This is the form used when the
expansion is integrated term by term along a contour. -/
theorem summable_vonMangoldt_mul_chi {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => (vonMangoldt n : ℂ) * (χ (n : ZMod N)) / (n : ℂ) ^ s) := by
  have h := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  rw [LSeriesSummable] at h
  refine h.congr (fun n => ?_)
  by_cases hn : n = 0
  · simp [hn]
  · simp [LSeries.term, hn, Pi.mul_apply, div_eq_mul_inv, mul_comm, mul_left_comm]

end BandCollapse
