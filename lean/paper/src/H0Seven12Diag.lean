import DNHol
import MellinDecaySix
import MellinInversion1
import H0Seven12Full

/-!
# Step (7.5) of Li–Liu Lemma 7.2: the diagonal density integral

The density series is (paper Section 4.3, formula (2.11))

  D_N(w) = Σ_{(n,N)=1} Λ(n)² n^{-1-w}        (Re w > 0),

and the diagonal is

  D(N) = N^{-1} Σ_{(n,N)=1} Λ(n)² φ(n/N)²,   φ(u) = u^{-1/2} Φ(u).

This module sets up the real majorant of `D_N` on a vertical line, its convergence, the
resulting uniform bound for `DN N w`, and the double contour integral of (7.5) (definition).
The evaluation (termwise integration and two Mellin inversions) is carried out in the
next round on top of the definitions here.
-/

namespace BandCollapse

open MeasureTheory Filter ArithmeticFunction
open scoped Topology BigOperators

/-- The real majorant of the density series on the vertical line `Re w = σ`:
`Σ_{(n,N)=1} Λ(n)² n^{-1-σ}`. -/
noncomputable def DNmajorant (N : ℕ) (σ : ℝ) : ℝ :=
  ∑' n : ℕ, (if Nat.Coprime n N then ((vonMangoldt n : ℝ)) ^ 2 else 0) * (n : ℝ) ^ (-(1 + σ))

/-- `Λ(n)² ≤ C_ε n^ε` in the form needed for the majorant comparison. -/
theorem vonMangoldt_sq_le_rpow {eps : ℝ} (heps : 0 < eps) (n : ℕ) :
    ((vonMangoldt n : ℝ)) ^ 2 ≤ (4 / eps ^ 2) * (n : ℝ) ^ eps := by
  have h := norm_vonMangoldt_sq_le heps n
  have hcast : ((vonMangoldt n : ℂ) ^ 2) =
      ((((vonMangoldt n : ℝ)) ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h
  exact h

/-- `n^{σ/2} n^{-1-σ} = n^{-1-σ/2}` (all `n`). -/
theorem nat_rpow_shift_eq (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (n : ℝ) ^ (σ / 2) * (n : ℝ) ^ (-(1 + σ)) = (n : ℝ) ^ (-(1 + σ / 2)) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [show ((0 : ℕ) : ℝ) = 0 by norm_num]
    rw [Real.zero_rpow (by linarith : σ / 2 ≠ 0),
      Real.zero_rpow (by linarith : (-(1 + σ)) ≠ 0),
      Real.zero_rpow (by linarith : (-(1 + σ / 2)) ≠ 0), mul_zero]
  · rw [← Real.rpow_add (by exact_mod_cast hn)]
    congr 1
    ring

/-- **Convergence of the majorant for `σ > 0`.** -/
theorem summable_DNmajorant {N : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n : ℕ =>
      (if Nat.Coprime n N then ((vonMangoldt n : ℝ)) ^ 2 else 0) * (n : ℝ) ^ (-(1 + σ))) := by
  have heps : 0 < σ / 2 := by linarith
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + σ / 2))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hcmp : Summable (fun n : ℕ => (4 / (σ / 2) ^ 2) * (n : ℝ) ^ (-(1 + σ / 2))) :=
    hbase.mul_left _
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hcmp
  · by_cases h : Nat.Coprime n N
    · rw [ite_eq_left h]
      positivity
    · rw [ite_eq_right h]
      positivity
  · by_cases h : Nat.Coprime n N
    · rw [ite_eq_left h]
      have hΛ := vonMangoldt_sq_le_rpow heps n
      calc ((vonMangoldt n : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 + σ))
          ≤ ((4 / (σ / 2) ^ 2) * (n : ℝ) ^ (σ / 2)) * (n : ℝ) ^ (-(1 + σ)) :=
            mul_le_mul_of_nonneg_right hΛ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        _ = (4 / (σ / 2) ^ 2) * ((n : ℝ) ^ (σ / 2) * (n : ℝ) ^ (-(1 + σ))) := by ring
        _ = (4 / (σ / 2) ^ 2) * (n : ℝ) ^ (-(1 + σ / 2)) := by rw [nat_rpow_shift_eq n hσ]
    · rw [ite_eq_right h]
      simp only [zero_mul]
      have : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 + σ / 2)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      nlinarith [show (0:ℝ) ≤ 4 / (σ/2)^2 by positivity]

/-- Pointwise norm of a term of the density series. -/
theorem norm_DN_term {N : ℕ} {σ : ℝ} (hσ : 0 < σ) {w : ℂ} (hw : w.re = 2 * σ) (n : ℕ) :
    ‖(if Nat.Coprime n N then ((vonMangoldt n : ℂ)) ^ 2 else 0) * (n : ℂ) ^ (-(1 + w))‖
      = (if Nat.Coprime n N then ((vonMangoldt n : ℝ)) ^ 2 else 0) *
        (n : ℝ) ^ (-(1 + 2 * σ)) := by
  by_cases h : Nat.Coprime n N
  · rw [ite_eq_left h, ite_eq_left h]
    have hΛnn : (0 : ℝ) ≤ (vonMangoldt n : ℝ) := vonMangoldt_nonneg
    have hΛcast : ‖((vonMangoldt n : ℂ)) ^ 2‖ = ((vonMangoldt n : ℝ)) ^ 2 := by
      have hcast : ((vonMangoldt n : ℂ) ^ 2) =
          ((((vonMangoldt n : ℝ)) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [norm_mul, hΛcast]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have hz : ((0 : ℂ)) ^ (-(1 + w)) = 0 := by
        rw [Complex.zero_cpow]
        intro hcon
        have hre := congrArg Complex.re hcon
        simp at hre
        linarith
      rw [show ((0 : ℕ) : ℂ) = (0 : ℂ) by norm_num, hz, norm_zero, mul_zero]
      have hz' : ((0 : ℝ)) ^ (-(1 + 2 * σ)) = 0 :=
        Real.zero_rpow (by linarith : (-(1 + 2 * σ)) ≠ 0)
      rw [show ((0 : ℕ) : ℝ) = (0 : ℝ) by norm_num, hz', mul_zero]
    · have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hnorm : ‖(n : ℂ) ^ (-(1 + w))‖ = (n : ℝ) ^ (-(1 + 2 * σ)) := by
        have := Complex.norm_cpow_eq_rpow_re_of_pos hpos (-(1 + w))
        simpa [Complex.ofReal_natCast, hw, mul_comm, mul_left_comm, mul_assoc] using this
      rw [hnorm]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul, norm_zero, zero_mul]

/-- **Uniform bound for the density series on a vertical line.** -/
theorem norm_DN_le {N : ℕ} {σ : ℝ} (hσ : 0 < σ) {w : ℂ} (hw : w.re = 2 * σ) :
    ‖DN N w‖ ≤ DNmajorant N (2 * σ) := by
  rw [DN_eq_tsum_nat]
  have h2σ : 0 < 2 * σ := by linarith
  have hsum : Summable (fun n : ℕ =>
      (if Nat.Coprime n N then ((vonMangoldt n : ℝ)) ^ 2 else 0) * (n : ℝ) ^ (-(1 + 2 * σ))) :=
    summable_DNmajorant h2σ
  have hsum' : Summable (fun n : ℕ =>
      ‖(if Nat.Coprime n N then ((vonMangoldt n : ℂ)) ^ 2 else 0) * (n : ℂ) ^ (-(1 + w))‖) := by
    refine hsum.congr (fun n => (norm_DN_term hσ hw n).symm)
  calc ‖(∑' n : ℕ, (if Nat.Coprime n N then ((vonMangoldt n : ℂ)) ^ 2 else 0) * (n : ℂ) ^ (-(1 + w)))‖
      ≤ ∑' n : ℕ, ‖(if Nat.Coprime n N then ((vonMangoldt n : ℂ)) ^ 2 else 0) * (n : ℂ) ^ (-(1 + w))‖ :=
        norm_tsum_le_tsum_norm hsum'
    _ = ∑' n : ℕ, (if Nat.Coprime n N then ((vonMangoldt n : ℝ)) ^ 2 else 0) * (n : ℝ) ^ (-(1 + 2 * σ)) :=
        tsum_congr (fun n => norm_DN_term hσ hw n)
    _ = DNmajorant N (2 * σ) := rfl

/-- **The double contour integral of (7.5).** -/
noncomputable def doubleContourDN (N : ℕ) (Φ : ℝ → ℂ) (σ : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) ^ 2 *
    ∫ t : ℝ, ∫ u : ℝ,
      mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I) *
      mellin Φ ((σ : ℂ) + (u : ℂ) * Complex.I) *
      ((N : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) + ((σ : ℂ) + (u : ℂ) * Complex.I))) *
      DN N (((σ : ℂ) + (t : ℂ) * Complex.I) + ((σ : ℂ) + (u : ℂ) * Complex.I))

/-- **(7.5) inversion data**: for a `C^7` window function supported with a margin, all
hypotheses of `MellinInversion1.mellinInversion_of_window` are available.  We package them
as the contour formula for `Φ` itself. -/
theorem Phi_eq_contour_of_ContDiff {Φ : ℝ → ℂ} {r σ : ℝ} (hr : 0 < r) (hr2 : r < 1 / 6)
    (hΦ : ContDiff ℝ 7 Φ)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 + r) (2 / 3 - r))
    (hσ : 0 < σ) {u : ℝ} (hu : 0 < u) :
    Φ u = (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
      (u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  obtain ⟨M₆, hPS⟩ := PhiSix_of_ContDiff hr hr2 hΦ hsupp
  have hcont : Continuous Φ := hPS.hcont 0 (by norm_num)
  have hMΦ : ∃ M : ℝ, ∀ x : ℝ, ‖Φ x‖ ≤ M := by
    refine exists_bound_of_continuous_of_support_subset (a := 1 / 3 + r) (b := 2 / 3 - r)
      hcont ?_
    intro x hx
    exact hsupp x hx
  obtain ⟨MΦ, hMΦ⟩ := hMΦ
  have hM₂ : ∃ M : ℝ, ∀ x : ℝ, ‖deriv (deriv Φ) x‖ ≤ M := by
    have hcont2 : Continuous (fun x : ℝ => (deriv^[2]) Φ x) := hPS.hcont 2 (by norm_num)
    have hcont2' : Continuous (fun x : ℝ => deriv (deriv Φ) x) := by
      simpa [Function.iterate_succ_apply', Function.iterate_one] using hcont2
    refine exists_bound_of_continuous_of_support_subset (a := 1 / 3) (b := 2 / 3) hcont2' ?_
    intro x hx
    have hx' : (deriv^[2]) Φ x ≠ 0 := by
      simpa [Function.iterate_succ_apply', Function.iterate_one] using hx
    exact hPS.hsupp 2 (by norm_num) x hx'
  obtain ⟨M₂, hM₂⟩ := hM₂
  have hsupp₂ : ∀ x : ℝ, deriv (deriv Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) := by
    intro x hx
    have hx' : (deriv^[2]) Φ x ≠ 0 := by
      simpa [Function.iterate_succ_apply', Function.iterate_one] using hx
    exact hPS.hsupp 2 (by norm_num) x hx'
  have hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) := by
    intro x hx
    have hx' : (deriv^[1]) Φ x ≠ 0 := by
      simpa [Function.iterate_one] using hx
    exact hPS.hsupp 1 (by norm_num) x hx'
  have hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x := hPS.hder 0 (by norm_num)
  have hcd : Continuous (deriv Φ) := by
    have h := hPS.hcont 1 (by norm_num)
    simpa [Function.iterate_one] using h
  have hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x := hPS.hder 1 (by norm_num)
  have hcd' : Continuous (deriv (deriv Φ)) := by
    have h := hPS.hcont 2 (by norm_num)
    simpa [Function.iterate_succ_apply', Function.iterate_one] using h
  have hsupp0 : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) :=
    hPS.hsupp 0 (by norm_num)
  have hφ := phi_eq_contour (Φ := Φ) (M₂ := M₂) (MΦ := MΦ) (σ := σ) hu hσ hMΦ hcont hM₂
    hsupp₂ hsupp0 hsupp' hdiff hcd hdiff' hcd'
  have hsqrt : ((Real.sqrt u : ℝ) : ℂ) = (u : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow]
    exact Complex.ofReal_cpow hu.le (1 / 2)
  have hne : ((Real.sqrt u : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt u := Real.sqrt_pos.mpr hu
    exact_mod_cast hpos.ne'
  have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  calc Φ u = ((Real.sqrt u : ℝ) : ℂ) * ((((Real.sqrt u : ℝ) : ℂ)⁻¹) * Φ u) := by
        field_simp
    _ = ((Real.sqrt u : ℝ) : ℂ) * ((1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
          (u : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by rw [hφ]
    _ = (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
          (u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
            mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
        rw [show ((Real.sqrt u : ℝ) : ℂ) *
            ((1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
              (u : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)) *
                mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I))
            = (1 / (2 * (Real.pi : ℂ))) * (((Real.sqrt u : ℝ) : ℂ) *
              ∫ t : ℝ, (u : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)) *
                mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)) by ring]
        rw [← MeasureTheory.integral_const_mul]
        congr 1
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        show ((Real.sqrt u : ℝ) : ℂ) * ((u : ℂ) ^ (-(1 / 2) - ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I))
          = (u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
            mellin Φ ((σ : ℂ) + (t : ℂ) * Complex.I)
        rw [hsqrt, ← mul_assoc, ← Complex.cpow_add _ _ hu0]
        congr 2
        push_cast
        ring

/-- `(1 + |t|)^{-6}` is integrable on `ℝ`. -/
theorem integrable_one_add_abs_rpow_neg_six :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-(6 : ℝ))) := by
  have hcont : Continuous fun t : ℝ => (1 + |t|) ^ (-(6 : ℝ)) := by
    have hbase : Continuous fun t : ℝ => ((1 + |t|) ^ 6)⁻¹ :=
      Continuous.inv₀ (by fun_prop : Continuous fun t : ℝ => (1 + |t|) ^ 6)
        (fun t => by positivity)
    refine hbase.congr (fun t => ?_)
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + |t|)]
    norm_num
  refine Integrable.mono' integrable_inv_one_add_sq hcont.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have h1 : (1 + |t|) ^ (-(6 : ℝ)) = ((1 + |t|) ^ 6)⁻¹ := by
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + |t|)]
    norm_num
  rw [h1]
  have h2 : (1 : ℝ) + t ^ 2 ≤ (1 + |t|) ^ 6 := by
    have hsq : (1 + |t|) ^ 2 = 1 + 2 * |t| + t ^ 2 := by
      rw [show (1 + |t|) ^ 2 = 1 + 2 * |t| + |t| ^ 2 by ring, sq_abs t]
    have hle : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
      rw [hsq]
      nlinarith [abs_nonneg t]
    exact le_trans hle (pow_le_pow_right₀ (show (1 : ℝ) ≤ 1 + |t| by linarith [abs_nonneg t])
      (by norm_num : (2 : ℕ) ≤ 6))
  rw [inv_eq_one_div, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity) h2

/-- The integrand of (7.5), as a function on the product space. -/
noncomputable def diagIntegrand (N : ℕ) (Φ : ℝ → ℂ) (σ : ℝ) (p : ℝ × ℝ) : ℂ :=
  let s : ℂ := (σ : ℂ) + (p.1 : ℂ) * Complex.I
  let z : ℂ := (σ : ℂ) + (p.2 : ℂ) * Complex.I
  mellin Φ s * mellin Φ z * (N : ℂ) ^ (s + z) * DN N (s + z)

end BandCollapse