/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ContourShiftEuler

/-!
# The single-slot functional `Λ_χ(h)`

This closes the contour-shift layer of `docs/LEMMA34-STATUS.md` §三.D for a single
character: the contour integral of `g_χ h/(1+s)` over the vertical line `Re s = α`
equals the Euler-expanded sum

  `Λ_χ(h) = -∑_n Λ(n) χ(n) n^{-1/2} H(n)`,

where `H(n) = ∫_t n^{-(α+it)} h(α+it)/(1+α+it) dt` is the paper's line functional
(`HlineOf`).

The proof chains three already-established results:

1. `gchi_mellin_shift` moves `∫ g_χ h/(1+s)` from `Re s = α` to `Re s = c > 1/2`;
2. `gchi_line_expansion` expands `g_χ` on `Re s = c` as its Dirichlet series and
   interchanges the sum with the integral;
3. `HlineOf_shift` moves each `n^{-s}` back to `Re s = α`, which turns the inner
   integrals into `H(n)`, and `n^{-(1/2+s)} = n^{-1/2} n^{-s}` supplies the factor.

## Hypotheses

`h` is assumed holomorphic on `Re s > 0`, with a quartic decay on the strip (used
to beat the `log(NT)(1+log T)` growth of `g_χ`, cf. (3.9)) and a quadratic decay
on the strip (used by the Mellin shift for `H(n)`). Both hold for the Schwartz test
functions of the paper; the quartic bound alone does not give the quadratic one at
`|t| ≤ 1` without a separate compactness argument, so it is kept as a hypothesis
rather than derived.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace BandCollapse

/-- `(n^{1/2+s})⁻¹ = n^{-1/2} · n^{-s}` for `n ≥ 1`. -/
lemma cpow_inv_half_add {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    ((n : ℂ) ^ ((1 / 2 : ℂ) + s))⁻¹
      = ((n : ℂ) ^ (-(1 / 2 : ℂ))) * ((n : ℂ) ^ (-s)) := by
  have hn0 : (n : ℂ) ≠ 0 := by
    have hpos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    exact_mod_cast hpos.ne'
  rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ hn0]
  congr 1
  ring

/-- The zero index contributes nothing: `0^{1/2+s}` has positive real part in the
exponent, hence is `0`, and `Λ(0) = 0`. -/
lemma eulerTerm_zero_eq_zero {c : ℝ} (hc : 0 ≤ c) (h : ℂ → ℂ) :
    (fun t : ℝ => ((0 : ℂ) ^ ((1 / 2 : ℂ) + ((c : ℂ) + (t : ℂ) * Complex.I)))⁻¹
        * (h ((c : ℂ) + (t : ℂ) * Complex.I) / (1 + ((c : ℂ) + (t : ℂ) * Complex.I))))
      = fun _ => 0 := by
  funext t
  have hne : ((1 / 2 : ℂ) + ((c : ℂ) + (t : ℂ) * Complex.I)) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  rw [Complex.zero_cpow hne, inv_zero, zero_mul]

set_option maxHeartbeats 1600000 in
/-- **The single-slot functional.**  For `0 < α ≤ c`, `c > 1/2`, `g_χ` holomorphic
on `Re s > 0` with the growth (3.9), and `h` as above,

  `∫_t g_χ(α+it) h(α+it)/(1+α+it) = -∑_n Λ(n) χ(n) n^{-1/2} H(n)`,

with `H(n) = HlineOf h α n`. -/
theorem gchi_single_slot {N : ℕ} [NeZero N] (hN : 1 ≤ N) (χ : DirichletCharacter ℂ N)
    {α c C_I C_h C_h2 : ℝ} (hα : 0 < α) (hαc : α ≤ c) (hc : 1 / 2 < c)
    (hCI : 0 ≤ C_I) (hCh : 0 ≤ C_h) (hCh2 : 0 ≤ C_h2)
    (hgchi_hol : DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re})
    (hgrowth : ∀ σ ∈ Set.Icc α c, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_I * Real.log ((N : ℝ) * (|t| + 2)) * (1 + Real.log (|t| + 2)))
    {h : ℂ → ℂ} (hhol : DifferentiableOn ℂ h {w : ℂ | 0 < w.re})
    (hcont : Continuous h)
    (hdecay4 : ∀ σ ∈ Set.Icc α c, ∀ t : ℝ, 1 ≤ |t| →
      ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_h / (1 + |t|) ^ 4)
    (hdecay2 : ∀ σ ∈ Set.Icc α c, ∀ t : ℝ,
      ‖h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_h2 / (1 + |t|) ^ 2) :
    (∫ t : ℝ, gchi N χ ((α : ℂ) + (t : ℂ) * Complex.I)
        * h ((α : ℂ) + (t : ℂ) * Complex.I) / (1 + (α : ℂ) + (t : ℂ) * Complex.I))
      = -∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (χ (n : ZMod N))
          * ((n : ℂ) ^ (-(1 / 2 : ℂ))) * HlineOf h α n := by
  have hαnn : (0 : ℝ) ≤ α := hα.le
  have hc0 : (0 : ℝ) ≤ c := by linarith
  -- (1) shift the left-hand side from `α` to `c`
  have hshiftL : (∫ t : ℝ, gchi N χ ((α : ℂ) + (t : ℂ) * Complex.I)
        * h ((α : ℂ) + (t : ℂ) * Complex.I) / (1 + (α : ℂ) + (t : ℂ) * Complex.I))
      = ∫ t : ℝ, gchi N χ ((c : ℂ) + (t : ℂ) * Complex.I)
        * h ((c : ℂ) + (t : ℂ) * Complex.I) / (1 + (c : ℂ) + (t : ℂ) * Complex.I) := by
    have hh := gchi_mellin_shift (N := N) hN χ hα hαc hCI hCh hgchi_hol hgrowth
      hhol hdecay4 (n := 1) (le_refl 1)
    simpa using hh
  -- (2) expand at `c`
  have hexp := gchi_line_expansion (N := N) χ (c := c) hc hcont
    (fun t => hdecay2 c ⟨hαc, le_refl c⟩ t)
  have hexp' : (∫ t : ℝ, gchi N χ ((c : ℂ) + (t : ℂ) * Complex.I)
        * h ((c : ℂ) + (t : ℂ) * Complex.I) / (1 + (c : ℂ) + (t : ℂ) * Complex.I))
      = -∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (χ (n : ZMod N))
          * ∫ t : ℝ, ((n : ℂ) ^ ((1 / 2 : ℂ) + ((c : ℂ) + (t : ℂ) * Complex.I)))⁻¹
              * (h ((c : ℂ) + (t : ℂ) * Complex.I)
                / (1 + ((c : ℂ) + (t : ℂ) * Complex.I))) := by
    rw [← hexp]
    exact integral_congr_ae (Eventually.of_forall (fun t => by ring))
  -- (3) each inner integral is `n^{-1/2} H(n)`
  have hinner : ∀ n : ℕ,
      (∫ t : ℝ, ((n : ℂ) ^ ((1 / 2 : ℂ) + ((c : ℂ) + (t : ℂ) * Complex.I)))⁻¹
          * (h ((c : ℂ) + (t : ℂ) * Complex.I)
            / (1 + ((c : ℂ) + (t : ℂ) * Complex.I))))
        = ((n : ℂ) ^ (-(1 / 2 : ℂ))) * HlineOf h α n := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn0 | hn
    · subst hn0
      push_cast
      rw [eulerTerm_zero_eq_zero hc0 h, integral_zero]
      simp
    · -- pull out `n^{-1/2}`
      have hsplit : (∫ t : ℝ,
            ((n : ℂ) ^ ((1 / 2 : ℂ) + ((c : ℂ) + (t : ℂ) * Complex.I)))⁻¹
              * (h ((c : ℂ) + (t : ℂ) * Complex.I)
                / (1 + ((c : ℂ) + (t : ℂ) * Complex.I))))
          = ((n : ℂ) ^ (-(1 / 2 : ℂ)))
            * ∫ t : ℝ, ((n : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)))
                * (h ((c : ℂ) + (t : ℂ) * Complex.I)
                  / (1 + ((c : ℂ) + (t : ℂ) * Complex.I))) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
        beta_reduce
        rw [cpow_inv_half_add hn]
        ring
      -- the shifted line integral is `HlineOf h c n`, hence `HlineOf h α n`
      have hline : (∫ t : ℝ, ((n : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)))
            * (h ((c : ℂ) + (t : ℂ) * Complex.I)
              / (1 + ((c : ℂ) + (t : ℂ) * Complex.I))))
          = HlineOf h α n := by
        have hsym : HlineOf h c n
            = ∫ t : ℝ, ((n : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)))
                * (h ((c : ℂ) + (t : ℂ) * Complex.I)
                  / (1 + ((c : ℂ) + (t : ℂ) * Complex.I))) := by
          unfold HlineOf
          exact integral_congr_ae (Eventually.of_forall (fun t => by ring))
        rw [← hsym]
        exact (HlineOf_shift (h := h) hα hαc hCh2 hhol
          (fun σ hσ t _ => hdecay2 σ hσ t) hn).symm
      rw [hsplit, hline]
  calc (∫ t : ℝ, gchi N χ ((α : ℂ) + (t : ℂ) * Complex.I)
        * h ((α : ℂ) + (t : ℂ) * Complex.I) / (1 + (α : ℂ) + (t : ℂ) * Complex.I))
      = _ := hshiftL
    _ = -∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (χ (n : ZMod N))
          * ∫ t : ℝ, ((n : ℂ) ^ ((1 / 2 : ℂ) + ((c : ℂ) + (t : ℂ) * Complex.I)))⁻¹
              * (h ((c : ℂ) + (t : ℂ) * Complex.I)
                / (1 + ((c : ℂ) + (t : ℂ) * Complex.I))) := hexp'
    _ = -∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (χ (n : ZMod N))
          * ((n : ℂ) ^ (-(1 / 2 : ℂ))) * HlineOf h α n := by
        congr 1
        exact tsum_congr (fun n => by rw [hinner n]; ring)

end BandCollapse
