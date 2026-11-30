import Mathlib
import KN212
import LogBound
import PNFactor

/-!
# DRAFT (2026-11-30): the Euler product `P_N` converges and is holomorphic on `Re w > 0`

Status: every declaration below is fully proved, with `#print axioms` equal to
`[propext, Classical.choice, Quot.sound]` for the headline results.  Checked with
`lake env lean drafts/PNprodHalfPlane.lean` from `lean/paper/`.  This file lives outside `src/`
on purpose: it is not in `lakefile.toml` `roots`, so `lake build` and `audit_all.py` do not see
it yet.

## What this settles

`VERIFICATION.md`, "Correction to the round-101 entry: P_N diverges for Re w < 1", concludes that
`P_N(w)` as an Euler product is "only defined for Re w > 1" and that the hypothesis
`1 < Re (s + z)` in `KN212_differentiableAt` "is not removable by better bounds".  The premise of
that entry is wrong: the factors are `p^(-w)/(p-2) ~ p^(-1-w)`, not `p^(-w)`, and
`sum_p p^(-1-sigma)` converges for every `sigma > 0`.  Numerically the product converges for every
real `w > 0` (partial products at `w = 0.8` and `0.5` settle at 1.717774 and 2.323363).

Here that is proved:

  summable_PNprod_term_pos       the terms are summable for `Re w > 0`
  multipliable_PNprod_pos        the product converges for `Re w > 0`
  summable_log_PNprod_pos        the logarithms of the factors are summable
  PNprod_eq_exp_log_pos          `P_N = exp (sum_p log (1 + ...))` on `Re w > 0`
  PNprod_differentiableAt_pos    **`P_N` is holomorphic on `Re w > 0`**
  KN212_differentiableAt_strip   **(2.12)'s `K_N` is holomorphic on `0 < Re s, Re z < 3/2`,
                                 with no hypothesis `1 < Re (s + z)`**

## Why the old proof stopped at `Re w > 1`

Two bounds were too lossy, not the mathematics:

1. `summable_PNprod_term` bounds `p^(-sigma)/(p-2)` by `p^(-sigma)` (it uses only `p - 2 >= 1`).
   With `p/(p-2) <= 3` one gets `3 p^(-(1+sigma))`, summable for every `sigma > 0`.
2. `norm_log_one_add_half_le_self` and `norm_inv_PNprod_factor_le` need `|z_p| <= 1/3` or `1/2`,
   which fails only for the single prime `p = 3` when `Re w` is small.  Mathlib's
   `Complex.norm_log_one_add_le` only needs `|z| < 1`; that one term is absorbed into the majorant
   through a constant (depending on `w`) times the summable weight `p^(-(2+Re w))`.

## To adopt

Split into `src/PNprodHalfPlane*.lean` (the section headings mark the natural cut points), add the
names to `roots`, then `LAKE_JOBS=6 lake build` and `python3 audit_all.py`.  `KN212_differentiableAt_strip`
can replace `KN212_differentiableAt`, whose extra hypothesis then disappears; `ENConcrete.lean`
and everything that feeds `Proposition 4.4` should be re-pointed at it.  Update the round-101
entry in `lean/VERIFICATION.md` and section 1h of `lean/BLOCKERS.md`.
-/

open MeasureTheory

namespace BandCollapse

/-- The size of an Euler-product term, written with real numbers. -/
theorem norm_PNprod_term_eq {p : ℕ} (hp : 2 < p) (w : ℂ) :
    ‖(p : ℂ) ^ (-w) / ((p : ℂ) - 2)‖ = (p : ℝ) ^ (-w.re) / ((p : ℝ) - 2) := by
  have hpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hcast : (p : ℂ) = ((p : ℝ) : ℂ) := by simp
  have hnum : ‖(p : ℂ) ^ (-w)‖ = (p : ℝ) ^ (-w.re) := by
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp
  have hden : ‖(p : ℂ) - 2‖ = (p : ℝ) - 2 := by
    rw [hcast]
    have : ((p : ℝ) : ℂ) - 2 = (((p : ℝ) - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [norm_div, hnum, hden]

/-- `p^(-σ) ≤ 1` for `σ ≥ 0`. -/
theorem rpow_neg_re_le_one {p : ℕ} (hp : 0 < p) {σ : ℝ} (hσ : 0 ≤ σ) : (p : ℝ) ^ (-σ) ≤ 1 := by
  calc (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_le_of_lt hp) (by linarith)
    _ = 1 := Real.rpow_zero _

/-- **The terms of `P_N`'s Euler product are summable for `Re w > 0`.**
`|p^(-w)/(p-2)| = p^(-Re w)/(p-2) ≤ 3 p^(-(1+Re w))` because `p/(p-2) ≤ 3` for `p ≥ 3`. -/
theorem summable_PNprod_term_pos {N : ℕ} {w : ℂ} (hw : 0 < w.re) :
    Summable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (p : ℂ) ^ (-w) / ((p : ℂ) - 2)) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + w.re))) :=
    (Real.summable_nat_rpow).mpr (by linarith)
  refine Summable.of_norm_bounded
    (g := fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} => 3 * (p : ℝ) ^ (-(1 + w.re)))
    ((hbase.subtype _).mul_left 3) (fun p => ?_)
  have hgt2 : (2 : ℕ) < (p : ℕ) := p.2.2.1
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt2
  have hpR : (0 : ℝ) < (p : ℝ) := by linarith
  rw [norm_PNprod_term_eq hgt2 w]
  have hpowne : (p : ℝ) ≠ 0 := by linarith
  have hspl : (p : ℝ) ^ (-(1 + w.re)) = (p : ℝ) ^ (-w.re) / (p : ℝ) := by
    rw [eq_div_iff hpowne, ← Real.rpow_add_one hpowne]
    congr 1
    ring
  rw [hspl]
  have hkey : (1 : ℝ) / ((p : ℝ) - 2) ≤ 3 / (p : ℝ) := by
    rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 2) hpR]
    nlinarith
  calc (p : ℝ) ^ (-w.re) / ((p : ℝ) - 2)
      = (p : ℝ) ^ (-w.re) * (1 / ((p : ℝ) - 2)) := by ring
    _ ≤ (p : ℝ) ^ (-w.re) * (3 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hkey (Real.rpow_nonneg hpR.le _)
    _ = 3 * ((p : ℝ) ^ (-w.re) / (p : ℝ)) := by ring

/-- **`P_N`'s Euler product converges for `Re w > 0`.** -/
theorem multipliable_PNprod_pos {N : ℕ} {w : ℂ} (hw : 0 < w.re) :
    Multipliable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2))) :=
  Complex.multipliable_one_add_of_summable (summable_PNprod_term_pos hw)

/-- **The logarithms of the factors of `P_N` are summable for `Re w > 0`.**
For `|z_p| ≤ 1/2` one uses `norm_log_one_add_half_le_self`.  The only prime where that can fail is
`p = 3`; its single term is absorbed into the majorant through the constant `K` (which depends on
`w` only) times the summable weight `p^(-(2+Re w))`. -/
theorem summable_log_PNprod_pos {N : ℕ} {w : ℂ} (hw : 0 < w.re) :
    Summable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      Complex.log (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2))) := by
  have hz : Summable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (p : ℂ) ^ (-w) / ((p : ℂ) - 2)) := summable_PNprod_term_pos (N := N) (w := w) hw
  set r : ℝ := (3 : ℝ) ^ (-w.re) with hr
  have hrpos : (0 : ℝ) < r := by
    rw [hr]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hrlt : r < 1 := by
    rw [hr]
    have hlt : (3 : ℝ) ^ (-w.re) < (3 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_zero] at hlt
    exact hlt
  have hnorm3 : ‖((3 : ℕ) : ℂ) ^ (-w) / (((3 : ℕ) : ℂ) - 2)‖ = r := by
    rw [norm_PNprod_term_eq (by norm_num) w]
    norm_num
    exact hr.symm
  set K : ℝ := (3 : ℝ) ^ (2 + w.re) * r ^ 2 / (2 * (1 - r)) with hK
  have hK0 : (0 : ℝ) ≤ K := by
    rw [hK]
    positivity
  have hbase : Summable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (p : ℝ) ^ (-(2 + w.re))) := ((Real.summable_nat_rpow).mpr (by linarith)).subtype _
  refine Summable.of_norm_bounded
    (g := fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (3 / 2) * ‖(p : ℂ) ^ (-w) / ((p : ℂ) - 2)‖ + K * (p : ℝ) ^ (-(2 + w.re)))
    ((hz.norm.mul_left (3 / 2)).add (hbase.mul_left K)) (fun p => ?_)
  have hpz : ‖(p : ℂ) ^ (-w) / ((p : ℂ) - 2)‖ < 1 := norm_PNprod_term p hw
  have hgt2 : (2 : ℕ) < (p : ℕ) := p.2.2.1
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hgt2
  have hnn : (0 : ℝ) ≤ K * (p : ℝ) ^ (-(2 + w.re)) := by positivity
  by_cases hhalf : ‖(p : ℂ) ^ (-w) / ((p : ℂ) - 2)‖ ≤ 1 / 2
  · linarith [Complex.norm_log_one_add_half_le_self hhalf]
  · -- the only prime with `|z_p| > 1/2` is `p = 3`
    have hbig : (1 : ℝ) / 2 < (p : ℝ) ^ (-w.re) / ((p : ℝ) - 2) := by
      rw [← norm_PNprod_term_eq hgt2 w]
      exact lt_of_not_ge hhalf
    have hle : (p : ℝ) ^ (-w.re) / ((p : ℝ) - 2) ≤ 1 / ((p : ℝ) - 2) :=
      div_le_div_of_nonneg_right (rpow_neg_re_le_one (Nat.zero_lt_of_lt hgt2) hw.le)
        (by linarith)
    have hbig' : (1 : ℝ) / 2 < 1 / ((p : ℝ) - 2) := lt_of_lt_of_le hbig hle
    have hkey := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)
      (by linarith : (0 : ℝ) < (p : ℝ) - 2)).mp hbig'
    have hpreal : (p : ℝ) < 4 := by linarith
    have hp3eq : (p : ℕ) = 3 := by
      have : (p : ℕ) < 4 := by exact_mod_cast hpreal
      have hge3 : (3 : ℕ) ≤ (p : ℕ) := by exact_mod_cast hgt2
      omega
    obtain ⟨val, hprime, _, _⟩ := p
    have hval : val = 3 := hp3eq
    show ‖Complex.log (1 + (val : ℂ) ^ (-w) / ((val : ℂ) - 2))‖ ≤
      (3 / 2) * ‖(val : ℂ) ^ (-w) / ((val : ℂ) - 2)‖ + K * (val : ℝ) ^ (-(2 + w.re))
    have hpz3 : ‖(val : ℂ) ^ (-w) / ((val : ℂ) - 2)‖ < 1 := hpz
    rw [hval] at hpz3 ⊢
    have h1 := Complex.norm_log_one_add_le hpz3
    rw [hnorm3] at h1 ⊢
    have hKv : K * ((3 : ℕ) : ℝ) ^ (-(2 + w.re)) = r ^ 2 / (2 * (1 - r)) := by
      rw [hK]
      push_cast
      have hcancel : (3 : ℝ) ^ (2 + w.re) * (3 : ℝ) ^ (-(2 + w.re)) = 1 := by
        rw [← Real.rpow_add (by norm_num)]
        simp
      field_simp
      exact hcancel
    rw [hKv]
    have hr1 : (1 - r : ℝ) ≠ 0 := by linarith
    have hconv : r ^ 2 * (1 - r)⁻¹ / 2 = r ^ 2 / (2 * (1 - r)) := by
      rw [inv_eq_one_div]
      field_simp
    rw [hconv] at h1
    have hle' : r ≤ (3 / 2) * r := by nlinarith
    linarith

/-- **`P_N` is the exponential of its logarithm series, on `Re w > 0`.** -/
theorem PNprod_eq_exp_log_pos {N : ℕ} {w : ℂ} (hw : 0 < w.re) :
    PNprod N w = Complex.exp (∑' p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N},
      Complex.log (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2))) := by
  rw [PNprod, ← Complex.cexp_tsum_eq_tprod]
  · intro p
    exact PNprod_factor_ne_zero p (by linarith : (0 : ℝ) < w.re)
  · exact summable_log_PNprod_pos hw


/-! ### The factors on `Re w > 0` -/

/-- **Each factor of `P_N` has positive real part on `Re w > 0`.** -/
theorem PNprod_factor_re_pos_pos {N : ℕ}
    (p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) {w : ℂ} (hw : 0 < w.re) :
    0 < (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2)).re := by
  have hz := norm_PNprod_term p hw
  have h1 : |((p : ℂ) ^ (-w) / ((p : ℂ) - 2)).re| ≤ ‖(p : ℂ) ^ (-w) / ((p : ℂ) - 2)‖ :=
    Complex.abs_re_le_norm _
  have h3 : |((p : ℂ) ^ (-w) / ((p : ℂ) - 2)).re| < 1 := lt_of_le_of_lt h1 hz
  have h2 : -1 < ((p : ℂ) ^ (-w) / ((p : ℂ) - 2)).re := (abs_lt.mp h3).1
  simp only [Complex.add_re, Complex.one_re]
  linarith

/-- **Each factor of `P_N` lies in the slit plane on `Re w > 0`.** -/
theorem PNprod_factor_mem_slitPlane_pos {N : ℕ}
    (p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) {w : ℂ} (hw : 0 < w.re) :
    1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) ∈ Complex.slitPlane :=
  Or.inl (PNprod_factor_re_pos_pos p hw)

/-- **The logarithm of each factor of `P_N` is holomorphic on `Re w > 0`.** -/
theorem differentiableAt_log_PNprod_factor_pos {N : ℕ}
    (p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ
      (fun w : ℂ => Complex.log (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2))) s := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ => 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2)) s :=
    differentiableAt_PNprod_factor p s
  have hmem : (1 + (p : ℂ) ^ (-s) / ((p : ℂ) - 2)) ∈ Complex.slitPlane :=
    PNprod_factor_mem_slitPlane_pos p hs
  rcases hmem with h | h
  · exact h1.clog (Or.inl h)
  · exact h1.clog (Or.inr h)

/-- **The logarithmic derivative of a factor of `P_N`, on `Re w > 0`.** -/
theorem hasDerivAt_log_PNprod_factor_pos {N : ℕ}
    (p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt
      (fun w : ℂ => Complex.log (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2)))
      (-((p : ℂ) ^ (-s) * Complex.log ((p : ℝ) : ℂ) / ((p : ℂ) - 2)) /
        (1 + (p : ℂ) ^ (-s) / ((p : ℂ) - 2))) s := by
  have hp : (p : ℂ) ≠ 0 := by
    have : (p : ℕ) ≠ 0 := (p.2.1.pos).ne'
    exact_mod_cast this
  have hcast : ((p : ℝ) : ℂ) = (p : ℂ) := by simp
  have hderiv : HasDerivAt (fun w : ℂ => (p : ℂ) ^ (-w))
      (-((p : ℂ) ^ (-s) * Complex.log ((p : ℝ) : ℂ))) s := by
    have h1 : HasDerivAt (fun w : ℂ => (p : ℂ) ^ ((-1 : ℂ) * w))
        (-((p : ℂ) ^ ((-1 : ℂ) * s) * Complex.log ((p : ℝ) : ℂ))) s := by
      rw [← hcast]
      simpa [mul_neg] using hasDerivAt_cpow_neg hp s
    have h2 : (fun w : ℂ => (p : ℂ) ^ (-w)) =ᶠ[nhds s] (fun w : ℂ => (p : ℂ) ^ ((-1 : ℂ) * w)) := by
      filter_upwards with w
      rw [show (-1 : ℂ) * w = -w by ring]
    have h3 : (p : ℂ) ^ ((-1 : ℂ) * s) = (p : ℂ) ^ (-s) := by
      rw [show (-1 : ℂ) * s = -s by ring]
    rw [h3] at h1
    exact h1.congr_of_eventuallyEq h2
  have hf : HasDerivAt (fun w : ℂ => 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2))
      (-((p : ℂ) ^ (-s) * Complex.log ((p : ℝ) : ℂ)) / ((p : ℂ) - 2)) s := by
    simpa using (hderiv.div_const ((p : ℂ) - 2)).const_add 1
  have hmem : (1 + (p : ℂ) ^ (-s) / ((p : ℂ) - 2)) ∈ Complex.slitPlane :=
    PNprod_factor_mem_slitPlane_pos p hs
  have := hf.clog hmem
  convert this using 2
  field_simp

/-! ### Elementary bounds on `ρ_p = p^(-c)/(p-2)` -/

/-- The bound `p^(-σ)/(p-2) ≤ 3 p^(-(1+σ))` for `p ≥ 3`. -/
theorem PNprod_term_bound_pos {p : ℕ} (hp : 3 ≤ p) {σ : ℝ} (_hσ : 0 < σ) :
    (p : ℝ) ^ (-σ) / ((p : ℝ) - 2) ≤ 3 * (p : ℝ) ^ (-(1 + σ)) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by
    have : (0 : ℕ) < p := by omega
    exact_mod_cast this
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpowne : (p : ℝ) ≠ 0 := by linarith
  have hspl : (p : ℝ) ^ (-(1 + σ)) = (p : ℝ) ^ (-σ) / (p : ℝ) := by
    rw [eq_div_iff hpowne, ← Real.rpow_add_one hpowne]
    congr 1
    ring
  rw [hspl]
  have hkey : (1 : ℝ) / ((p : ℝ) - 2) ≤ 3 / (p : ℝ) := by
    rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 2) hpR]
    nlinarith
  calc (p : ℝ) ^ (-σ) / ((p : ℝ) - 2)
      = (p : ℝ) ^ (-σ) * (1 / ((p : ℝ) - 2)) := by ring
    _ ≤ (p : ℝ) ^ (-σ) * (3 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hkey (Real.rpow_nonneg hpR.le _)
    _ = 3 * ((p : ℝ) ^ (-σ) / (p : ℝ)) := by ring

/-- `ρ_p < 1` for `p ≥ 3`. -/
theorem PNprod_deriv_rho_lt_one {p : ℕ} (hp : 3 ≤ p) {c : ℝ} (hc : 0 < c) :
    (p : ℝ) ^ (-c) / ((p : ℝ) - 2) < 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by
    have : (1 : ℕ) < p := by omega
    exact_mod_cast this
  have hp2 : (2 : ℝ) < (p : ℝ) := by
    have : (2 : ℕ) < p := by omega
    exact_mod_cast this
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpowlt : (p : ℝ) ^ (-c) < 1 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt hp1 (show (-c : ℝ) < 0 by linarith)
    rw [Real.rpow_zero] at h
    exact h
  have hle : (1 : ℝ) ≤ (p : ℝ) - 2 := by linarith
  exact (div_lt_one (by linarith : (0 : ℝ) < (p : ℝ) - 2)).mpr (lt_of_lt_of_le hpowlt hle)

/-- **The derivative of the logarithm of a factor, bounded uniformly on `Re y ≥ c`.** -/
theorem norm_deriv_log_PNprod_factor_le_pos {N : ℕ}
    (p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N}) {y : ℂ} {c : ℝ} (hc : c ≤ y.re) (hc0 : 0 < c) :
    ‖-((p : ℂ) ^ (-y) * Complex.log ((p : ℝ) : ℂ) / ((p : ℂ) - 2)) /
        (1 + (p : ℂ) ^ (-y) / ((p : ℂ) - 2))‖
      ≤ (((p : ℝ) ^ (-c) / ((p : ℝ) - 2)) / (1 - (p : ℝ) ^ (-c) / ((p : ℝ) - 2))) * Real.log (p : ℝ) := by
  have hgt2 : (2 : ℕ) < (p : ℕ) := p.2.2.1
  have hp3 : (3 : ℕ) ≤ (p : ℕ) := by omega
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hgt2
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
    have : (1 : ℕ) ≤ (p : ℕ) := by omega
    exact_mod_cast this
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hgt2
  have hcast : (p : ℂ) = ((p : ℝ) : ℂ) := by simp
  have hlogC : Complex.log ((p : ℝ) : ℂ) = (Real.log (p : ℝ) : ℂ) :=
    (Complex.ofReal_log hpR.le).symm
  have hlogpos : (0 : ℝ) ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  set ρ : ℝ := (p : ℝ) ^ (-c) / ((p : ℝ) - 2) with hρdef
  have hpowc : (p : ℝ) ^ (-y.re) ≤ (p : ℝ) ^ (-c) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hzle : ‖(p : ℂ) ^ (-y) / ((p : ℂ) - 2)‖ ≤ ρ := by
    rw [norm_PNprod_term_eq hgt2 y]
    exact div_le_div_of_nonneg_right hpowc (by linarith)
  have hρlt : ρ < 1 := PNprod_deriv_rho_lt_one hp3 hc0
  have hρpos : (0 : ℝ) < ρ := by
    rw [hρdef]
    exact div_pos (Real.rpow_pos_of_pos hpR _) (by linarith)
  have hinv : ‖(1 + (p : ℂ) ^ (-y) / ((p : ℂ) - 2))⁻¹‖ ≤ (1 - ρ)⁻¹ := by
    have hlow : 1 - ρ ≤ ‖1 + (p : ℂ) ^ (-y) / ((p : ℂ) - 2)‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-((p : ℂ) ^ (-y) / ((p : ℂ) - 2)))
      simp only [norm_neg, norm_one, sub_neg_eq_add] at h
      linarith
    rw [norm_inv]
    simp only [← one_div]
    exact one_div_le_one_div_of_le (by linarith) hlow
  have h1 : ‖-((p : ℂ) ^ (-y) * Complex.log ((p : ℝ) : ℂ) / ((p : ℂ) - 2))‖
      = Real.log (p : ℝ) * (p : ℝ) ^ (-y.re) / ((p : ℝ) - 2) := by
    rw [norm_neg, norm_div, norm_mul, hlogC, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hlogpos]
    have hpow : ‖(p : ℂ) ^ (-y)‖ = (p : ℝ) ^ (-y.re) := by
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpR]
      simp
    have hdenn : ‖(p : ℂ) - 2‖ = (p : ℝ) - 2 := by
      rw [hcast]
      have : ((p : ℝ) : ℂ) - 2 = (((p : ℝ) - 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hpow, hdenn]
    ring
  have hzleR : (p : ℝ) ^ (-y.re) / ((p : ℝ) - 2) ≤ ρ := by
    rw [← norm_PNprod_term_eq hgt2 y]
    exact hzle
  have hprod : (0 : ℝ) ≤ Real.log (p : ℝ) * ((p : ℝ) ^ (-y.re) / ((p : ℝ) - 2)) :=
    mul_nonneg hlogpos (div_nonneg (Real.rpow_nonneg hpR.le _) (by linarith))
  have hinvpos : (0 : ℝ) ≤ (1 - ρ)⁻¹ := inv_nonneg.mpr (by linarith)
  rw [div_eq_mul_inv, norm_mul, h1]
  calc Real.log (p : ℝ) * (p : ℝ) ^ (-y.re) / ((p : ℝ) - 2) *
          ‖(1 + (p : ℂ) ^ (-y) / ((p : ℂ) - 2))⁻¹‖
      = (Real.log (p : ℝ) * ((p : ℝ) ^ (-y.re) / ((p : ℝ) - 2))) *
          ‖(1 + (p : ℂ) ^ (-y) / ((p : ℂ) - 2))⁻¹‖ := by ring
    _ ≤ (Real.log (p : ℝ) * ((p : ℝ) ^ (-y.re) / ((p : ℝ) - 2))) * (1 - ρ)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv hprod
    _ ≤ (Real.log (p : ℝ) * ρ) * (1 - ρ)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzleR hlogpos) hinvpos
    _ = (ρ / (1 - ρ)) * Real.log (p : ℝ) := by
        rw [div_eq_mul_inv]
        ring

/-! ### A derivative bound that is uniform on a half-plane `Re y ≥ c > 0` -/

/-- The constant that absorbs the single prime `3` into a summable majorant. -/
noncomputable def KC (c : ℝ) : ℝ :=
  (3 : ℝ) ^ (2 + c) * (((3 : ℝ) ^ (-c)) / (1 - (3 : ℝ) ^ (-c))) * Real.log 3

theorem rho_three_lt_one {c : ℝ} (hc : 0 < c) : (3 : ℝ) ^ (-c) < 1 := by
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) (show (-c : ℝ) < 0 by linarith)
  rw [Real.rpow_zero] at h
  exact h

theorem KC_nonneg {c : ℝ} (hc : 0 < c) : (0 : ℝ) ≤ KC c := by
  unfold KC
  have h1 : (0 : ℝ) < (3 : ℝ) ^ (-c) := by positivity
  have h2 : (0 : ℝ) < 1 - (3 : ℝ) ^ (-c) := by linarith [rho_three_lt_one hc]
  exact mul_nonneg (mul_nonneg (by positivity) (div_nonneg h1.le h2.le)) (by positivity)

/-- `ρ_p = p^(-c)/(p-2) ≤ 1/3` for `p ≥ 5`. -/
theorem PNprod_rho_le_third_of_five {p : ℕ} (hp : 5 ≤ p) {c : ℝ} (hc : 0 < c) :
    (p : ℝ) ^ (-c) / ((p : ℝ) - 2) ≤ 1 / 3 := by
  have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have hp3 : (3 : ℝ) ≤ (p : ℝ) - 2 := by linarith
  have hpowle : (p : ℝ) ^ (-c) ≤ 1 := by
    calc (p : ℝ) ^ (-c) ≤ (p : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      _ = 1 := Real.rpow_zero _
  calc (p : ℝ) ^ (-c) / ((p : ℝ) - 2) ≤ 1 / ((p : ℝ) - 2) :=
        div_le_div_of_nonneg_right hpowle (by linarith)
    _ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- The bound `ρ_p/(1-ρ_p) · log p` by a fixed multiple of `log p · p^(-(1+c))`, except at `p = 3`,
where the exception is carried by `KC c · p^(-(2+c))`. -/
theorem PNprod_deriv_bound_le {p : ℕ} (hp : p = 3 ∨ 5 ≤ p) {c : ℝ} (hc : 0 < c) :
    ((p : ℝ) ^ (-c) / ((p : ℝ) - 2)) / (1 - (p : ℝ) ^ (-c) / ((p : ℝ) - 2)) * Real.log (p : ℝ)
      ≤ (9 / 2) * (Real.log (p : ℝ) * (p : ℝ) ^ (-(1 + c))) + KC c * (p : ℝ) ^ (-(2 + c)) := by
  rcases hp with rfl | hp5
  · push_cast
    have hρlt := rho_three_lt_one hc
    have hρpos : (0 : ℝ) < (3 : ℝ) ^ (-c) := by positivity
    have hKC : KC c * (3 : ℝ) ^ (-(2 + c)) = ((3 : ℝ) ^ (-c) / (1 - (3 : ℝ) ^ (-c))) * Real.log 3 := by
      rw [KC]
      have hcancel : (3 : ℝ) ^ (2 + c) * (3 : ℝ) ^ (-(2 + c)) = 1 := by
        rw [← Real.rpow_add (by norm_num)]
        simp
      field_simp
      exact hcancel
    rw [show ((3 : ℝ) - 2) = 1 by norm_num, div_one, hKC]
    have hnn : (0 : ℝ) ≤ (9 / 2) * (Real.log 3 * (3 : ℝ) ^ (-(1 + c))) := by positivity
    linarith
  · have hρ := PNprod_rho_le_third_of_five hp5 hc
    have hlogpos : (0 : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by
          have h : (1 : ℕ) ≤ p := by omega
          exact_mod_cast h)
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hpR : (0 : ℝ) < (p : ℝ) := by linarith
    have hρpos : (0 : ℝ) ≤ (p : ℝ) ^ (-c) / ((p : ℝ) - 2) :=
      div_nonneg (Real.rpow_nonneg hpR.le _) (by linarith)
    have h1ρ : (0 : ℝ) < 1 - (p : ℝ) ^ (-c) / ((p : ℝ) - 2) := by linarith
    have hinvle : 1 / (1 - (p : ℝ) ^ (-c) / ((p : ℝ) - 2)) ≤ 3 / 2 := by
      rw [div_le_iff₀ h1ρ]
      linarith
    have hprod : (0 : ℝ) ≤ ((p : ℝ) ^ (-c) / ((p : ℝ) - 2)) * Real.log (p : ℝ) :=
      mul_nonneg hρpos hlogpos
    have hsplit : (p : ℝ) ^ (-c) / ((p : ℝ) - 2) / (1 - (p : ℝ) ^ (-c) / ((p : ℝ) - 2)) *
          Real.log (p : ℝ)
        = ((p : ℝ) ^ (-c) / ((p : ℝ) - 2)) * Real.log (p : ℝ) *
            (1 / (1 - (p : ℝ) ^ (-c) / ((p : ℝ) - 2))) := by ring
    rw [hsplit]
    calc ((p : ℝ) ^ (-c) / ((p : ℝ) - 2)) * Real.log (p : ℝ) *
            (1 / (1 - (p : ℝ) ^ (-c) / ((p : ℝ) - 2)))
        ≤ ((p : ℝ) ^ (-c) / ((p : ℝ) - 2)) * Real.log (p : ℝ) * (3 / 2) :=
          mul_le_mul_of_nonneg_left hinvle hprod
      _ = (3 / 2) * (Real.log (p : ℝ) * ((p : ℝ) ^ (-c) / ((p : ℝ) - 2))) := by ring
      _ ≤ (3 / 2) * (Real.log (p : ℝ) * (3 * (p : ℝ) ^ (-(1 + c)))) := by
          have hb : (p : ℝ) ^ (-c) / ((p : ℝ) - 2) ≤ 3 * (p : ℝ) ^ (-(1 + c)) := by
            have h3p : (3 : ℕ) ≤ p := by omega
            exact PNprod_term_bound_pos h3p hc
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hlogpos) (by norm_num)
      _ = (9 / 2) * (Real.log (p : ℝ) * (p : ℝ) ^ (-(1 + c))) := by ring
      _ ≤ (9 / 2) * (Real.log (p : ℝ) * (p : ℝ) ^ (-(1 + c))) +
            KC c * (p : ℝ) ^ (-(2 + c)) := by
          have : (0 : ℝ) ≤ KC c * (p : ℝ) ^ (-(2 + c)) :=
            mul_nonneg (KC_nonneg hc) (by positivity)
          linarith

/-- **The bound on the derivatives is summable.** -/
theorem summable_deriv_bound_PNprod_pos {N : ℕ} {c : ℝ} (hc : 0 < c) :
    Summable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (((p : ℝ) ^ (-c) / ((p : ℝ) - 2)) / (1 - (p : ℝ) ^ (-c) / ((p : ℝ) - 2))) * Real.log (p : ℝ)) := by
  have h1 : Summable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      (9 / 2) * (Real.log (p : ℝ) * (p : ℝ) ^ (-(1 + c)))) :=
    (summable_log_mul_rpow_neg hc).subtype _ |>.mul_left (9 / 2)
  have h2 : Summable (fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
      KC c * (p : ℝ) ^ (-(2 + c))) :=
    ((Real.summable_nat_rpow).mpr (by linarith)).subtype _ |>.mul_left (KC c)
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) (h1.add h2)
  · have hgt2 : (2 : ℕ) < (p : ℕ) := p.2.2.1
    have hp3 : (3 : ℕ) ≤ (p : ℕ) := by omega
    have hlogpos : (0 : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by
      have h : (1 : ℕ) ≤ (p : ℕ) := by omega
      exact_mod_cast h)
    have hρlt : (p : ℝ) ^ (-c) / ((p : ℝ) - 2) < 1 := PNprod_deriv_rho_lt_one hp3 hc
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hgt2
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hgt2
    exact mul_nonneg
      (div_nonneg (div_nonneg (Real.rpow_nonneg hpR.le _) (by linarith))
        (sub_nonneg.mpr hρlt.le)) hlogpos
  · have hprime := p.2.1
    have hgt2 : (2 : ℕ) < (p : ℕ) := p.2.2.1
    have hp : (p : ℕ) = 3 ∨ 5 ≤ (p : ℕ) := by
      rcases hprime.eq_two_or_odd with h | h
      · omega
      · omega
    exact PNprod_deriv_bound_le hp hc

/-- **`P_N` is holomorphic on `Re w > 0`.** -/
theorem PNprod_differentiableAt_pos {N : ℕ} {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun w : ℂ => PNprod N w) s := by
  classical
  set c : ℝ := s.re / 2 with hc_def
  have hc : 0 < c := by rw [hc_def]; linarith
  have hmem : s ∈ {y : ℂ | c < y.re} := by
    simp only [Set.mem_ofPred_eq, hc_def]
    linarith
  have hL : DifferentiableAt ℂ (fun w : ℂ =>
      ∑' p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N},
        Complex.log (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2))) s := by
    refine (hasDerivAt_tsum_of_isPreconnected (𝕜 := ℂ) (F := ℂ)
      (u := fun p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N} =>
        (((p : ℝ) ^ (-c) / ((p : ℝ) - 2)) / (1 - (p : ℝ) ^ (-c) / ((p : ℝ) - 2))) * Real.log (p : ℝ))
      (t := {y : ℂ | c < y.re})
      (g := fun p w => Complex.log (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2)))
      (g' := fun p w => -((p : ℂ) ^ (-w) * Complex.log ((p : ℝ) : ℂ) /
        ((p : ℂ) - 2)) / (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2)))
      (summable_deriv_bound_PNprod_pos hc) (isOpen_re_gt c) (isPreconnected_re_gt c)
      ?_ ?_ hmem ?_ hmem).differentiableAt
    · intro p y hy
      simp only [Set.mem_ofPred_eq] at hy
      exact hasDerivAt_log_PNprod_factor_pos p (by linarith)
    · intro p y hy
      simp only [Set.mem_ofPred_eq] at hy
      exact norm_deriv_log_PNprod_factor_le_pos p hy.le hc
    · exact summable_log_PNprod_pos hs
  have hcomp : DifferentiableAt ℂ
      (fun w : ℂ => Complex.exp (∑' p : {p : ℕ // p.Prime ∧ p > 2 ∧ ¬ p ∣ N},
        Complex.log (1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2)))) s :=
    Complex.differentiableAt_exp.comp s hL
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_re_gt 0).mem_nhds hs] with w hw
  exact PNprod_eq_exp_log_pos (by simpa using hw)

/-- **`K_N` of (2.12) is holomorphic in `s` on the paper's strip `0 < Re s, Re z < 3/2`.**
This is `KN212_differentiableAt` without its extra hypothesis `1 < Re (s + z)`. -/
theorem KN212_differentiableAt_strip {N : ℕ} (hN : 0 < N) (S : ℂ) {s z : ℂ}
    (hs1 : 0 < s.re) (hs2 : s.re < 3 / 2) (hz1 : 0 < z.re) (hz2 : z.re < 3 / 2) :
    DifferentiableAt ℂ (fun w : ℂ => KN212 N S w z) s := by
  unfold KN212
  have hpi : DifferentiableAt ℂ (fun w : ℂ => ((Real.pi : ℂ) / N) ^ (w + z)) s :=
    cpow_pi_div_differentiableAt hN z s
  have hsz : 0 < (s + z).re := by
    rw [Complex.add_re]
    linarith
  have hP : DifferentiableAt ℂ (fun w : ℂ => PNprod N (w + z)) s :=
    (PNprod_differentiableAt_pos (N := N) (s := s + z) hsz).comp s
      (differentiableAt_id.add (differentiableAt_const (c := z)))
  have hz : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (1 - (w + z))) s :=
    zeta_one_sub_differentiableAt hs1 hz1
  have hX1 : DifferentiableAt ℂ (fun w : ℂ => X1 w * X1 z) s :=
    (X1_differentiableAt hs1 hs2).mul (differentiableAt_const (c := X1 z))
  simpa only [Pi.mul_apply, mul_assoc] using ((((hpi.mul hP).mul hz).mul hX1)).const_mul S

end BandCollapse
