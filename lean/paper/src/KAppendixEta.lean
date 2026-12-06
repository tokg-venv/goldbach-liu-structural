/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KAppendix
import Mathlib.Analysis.Complex.RemovableSingularity

set_option autoImplicit false

/-! # Dirichlet eta and Abel damping in Appendix K -/

noncomputable section

open Filter
open scoped Topology

namespace BandCollapse

private def etaDampedPower (ε : ℝ) (w : ℂ) (x : ℝ) : ℂ :=
  (Real.exp (-(ε * x)) : ℂ) * (x : ℂ) ^ (-w)

/-- Pair adjacent terms so that the series at zero damping converges
absolutely as a series of pairs on the open right half-plane. -/
def etaPair (ε : ℝ) (w : ℂ) (n : ℕ) : ℂ :=
  etaDampedPower ε w (2 * n + 1) - etaDampedPower ε w (2 * n + 2)

/-- Abel-regularised Dirichlet eta, with the terms grouped in consecutive pairs. -/
def etaEps (ε : ℝ) (w : ℂ) : ℂ := ∑' n : ℕ, etaPair ε w n

/-- Dirichlet eta, obtained at zero damping. -/
def eta (w : ℂ) : ℂ := etaEps 0 w

private def etaDampedDeriv (ε : ℝ) (w : ℂ) (x : ℝ) : ℂ :=
  (Real.exp (-(ε * x)) : ℂ) *
    ((-(ε : ℂ)) * (x : ℂ) ^ (-w) + (-w) * (x : ℂ) ^ (-w - 1))

private theorem hasDerivAt_etaDampedPower {ε x : ℝ} {w : ℂ} (hw : 0 < w.re) (hx : 0 < x) :
    HasDerivAt (etaDampedPower ε w) (etaDampedDeriv ε w x) x := by
  have hwc : w ≠ 0 := by
    intro h
    simp [h] at hw
  have hr : HasDerivAt (fun y : ℝ => -(ε * y)) (-ε) x := by
    simpa only [neg_mul, mul_one] using (hasDerivAt_id' x).const_mul (-ε)
  have he : HasDerivAt (fun y : ℝ => (Real.exp (-(ε * y)) : ℂ))
      ((Real.exp (-(ε * x)) : ℂ) * -(ε : ℂ)) x := by
    change HasDerivAt ((Complex.ofRealCLM : ℝ → ℂ) ∘ fun y => Real.exp (-(ε * y))) _ x
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_neg]
      using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hr.exp
  have hm := he.mul (hasDerivAt_ofReal_cpow_const hx.ne' (neg_ne_zero.mpr hwc))
  convert hm using 1
  · rfl
  · unfold etaDampedDeriv
    ring

private theorem damping_mul_exp_le_inv {ε x : ℝ} (hx : 0 < x) :
    ε * Real.exp (-(ε * x)) ≤ x⁻¹ := by
  have h : ε * x * Real.exp (-(ε * x)) ≤ 1 := calc
    _ ≤ Real.exp (ε * x) * Real.exp (-(ε * x)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (ε * x)])
        (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← one_div]
  apply (le_div_iff₀ hx).2
  simpa only [mul_right_comm ε] using h

private theorem norm_etaDampedDeriv_le {ε x : ℝ} {w : ℂ}
    (hε : 0 ≤ ε) (hx : 0 < x) :
    ‖etaDampedDeriv ε w x‖ ≤ (1 + ‖w‖) * x ^ (-w.re - 1) := by
  have hexp : Real.exp (-(ε * x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε hx.le))
  have hpow : 0 ≤ x ^ (-w.re - 1) := Real.rpow_nonneg hx.le _
  have hpow' : 0 ≤ x ^ (-w.re) := Real.rpow_nonneg hx.le _
  calc
    _ ≤ Real.exp (-(ε * x)) * (ε * x ^ (-w.re) + ‖w‖ * x ^ (-w.re - 1)) := by
      unfold etaDampedDeriv
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq ?_) (Real.exp_pos _).le
      rw [norm_mul, norm_mul, norm_neg, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hε, Complex.norm_cpow_eq_rpow_re_of_pos hx,
        Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp
    _ = (ε * Real.exp (-(ε * x))) * x ^ (-w.re) +
        Real.exp (-(ε * x)) * ‖w‖ * x ^ (-w.re - 1) := by ring
    _ ≤ x⁻¹ * x ^ (-w.re) + 1 * ‖w‖ * x ^ (-w.re - 1) :=
      add_le_add (mul_le_mul_of_nonneg_right (damping_mul_exp_le_inv hx) hpow')
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)) hpow)
    _ = _ := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]
      rw [show -1 + -w.re = -w.re - 1 by ring]
      ring

/-- A summable majorant for the paired terms, uniform for nonnegative damping
and for parameters with real part at least a fixed positive exponent. -/
theorem norm_etaPair_le {ε r : ℝ} {w : ℂ} (hr : 0 < r) (hw : r ≤ w.re)
    (hε : 0 ≤ ε) (n : ℕ) :
    ‖etaPair ε w n‖ ≤ (1 + ‖w‖) * (n + 1 : ℝ) ^ (-r - 1) := by
  let a : ℝ := 2 * n + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hna : (n + 1 : ℝ) ≤ a := by dsimp [a]; linarith [show 0 ≤ (n : ℝ) by positivity]
  have hbound (x : ℝ) (hx : x ∈ Set.Ico a (a + 1)) :
      ‖etaDampedDeriv ε w x‖ ≤ (1 + ‖w‖) * (n + 1 : ℝ) ^ (-r - 1) := by
    have hx₀ : 0 < x := ha.trans_le hx.1
    have hx₁ : (n + 1 : ℝ) ≤ x := hna.trans hx.1
    apply (norm_etaDampedDeriv_le hε hx₀).trans
    gcongr
    calc
      x ^ (-w.re - 1) ≤ (n + 1 : ℝ) ^ (-w.re - 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hx₁ (by linarith)
      _ ≤ (n + 1 : ℝ) ^ (-r - 1) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [show 0 ≤ (n : ℝ) by positivity]) (by linarith)
  have hd (x : ℝ) (hx : x ∈ Set.Icc a (a + 1)) :
      HasDerivWithinAt (etaDampedPower ε w) (etaDampedDeriv ε w x) (Set.Icc a (a + 1)) x :=
    (hasDerivAt_etaDampedPower (hr.trans_le hw) (ha.trans_le hx.1)).hasDerivWithinAt
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd hbound (a + 1)
    (Set.right_mem_Icc.mpr (by linarith : a ≤ a + 1))
  unfold etaPair
  rw [norm_sub_rev]
  change ‖etaDampedPower ε w (2 * (n : ℝ) + 2) - etaDampedPower ε w a‖ ≤ _
  rw [show 2 * (n : ℝ) + 2 = a + 1 by dsimp [a]; ring]
  simpa only [add_sub_cancel_left, mul_one] using hh

private theorem summable_etaPair_bound {r : ℝ} (hr : 0 < r) (w : ℂ) :
    Summable (fun n : ℕ => (1 + ‖w‖) * (n + 1 : ℝ) ^ (-r - 1)) := by
  have hs := (Real.summable_nat_rpow (p := -r - 1)).2 (by linarith)
  have ht := (summable_nat_add_iff 1).2 hs
  simpa only [Nat.cast_add, Nat.cast_one] using ht.mul_left (1 + ‖w‖)

/-- The damped (or zero-damped) paired eta series converges in the right half-plane. -/
theorem summable_etaPair {ε : ℝ} {w : ℂ} (hε : 0 ≤ ε) (hw : 0 < w.re) :
    Summable (etaPair ε w) :=
  (summable_etaPair_bound hw w).of_norm_bounded (norm_etaPair_le hw le_rfl hε)

/-- Abel damping tends to the undamped eta value through nonnegative dampings. -/
theorem etaEps_tendsto {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun ε => etaEps ε w) (𝓝[Set.Ici (0 : ℝ)] 0) (𝓝 (eta w)) := by
  unfold eta etaEps
  apply tendsto_tsum_of_dominated_convergence (summable_etaPair_bound hw w)
  · intro n
    have hcont : Continuous (fun ε : ℝ => etaPair ε w n) := by
      unfold etaPair etaDampedPower
      exact ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const).sub
        ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)
    exact hcont.continuousAt.continuousWithinAt
  · filter_upwards [eventually_mem_nhdsWithin] with ε hε n
    exact norm_etaPair_le hw le_rfl hε n

/-- Uniform linear growth in the imaginary direction, valid on each positive
half-plane bounded away from the imaginary axis. -/
theorem norm_etaEps_le {ε r : ℝ} {w : ℂ} (hr : 0 < r) (hw : r ≤ w.re) (hε : 0 ≤ ε) :
    ‖etaEps ε w‖ ≤ (1 + ‖w‖) * ∑' n : ℕ, (n + 1 : ℝ) ^ (-r - 1) := by
  have hs := (summable_etaPair hε (hr.trans_le hw)).norm
  unfold etaEps
  calc
    _ ≤ ∑' n : ℕ, ‖etaPair ε w n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, (1 + ‖w‖) * (n + 1 : ℝ) ^ (-r - 1) :=
      hs.tsum_le_tsum (fun n => norm_etaPair_le hr hw hε n) (summable_etaPair_bound hr w)
    _ = _ := tsum_mul_left


private def etaDirichletTerm (ε : ℝ) (w : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * etaDampedPower ε w (n + 1)

private theorem etaDirichletTerm_eq (ε : ℝ) (w : ℂ) (n : ℕ) :
    etaDirichletTerm ε w n =
      etaCoeff (n + 1) * (Real.exp (-(ε * (n + 1 : ℝ))) : ℂ) * (n + 1 : ℂ) ^ (-w) := by
  have hbase : ((n + 1 : ℝ) : ℂ) = (n + 1 : ℂ) := by push_cast; rfl
  simp [etaDirichletTerm, etaDampedPower, etaCoeff, hbase, mul_assoc]

private theorem etaPair_eq_terms (ε : ℝ) (w : ℂ) (n : ℕ) :
    etaPair ε w n =
      etaDirichletTerm ε w (2 * n) + etaDirichletTerm ε w (2 * n + 1) := by
  simp only [etaPair, etaDirichletTerm, pow_add, pow_mul, neg_one_sq, one_pow, pow_one,
    one_mul, neg_one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [show 2 * (n : ℝ) + 1 + 1 = 2 * (n : ℝ) + 2 by ring]
  ring

private theorem sum_etaDirichletTerm_even (ε : ℝ) (w : ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range (2 * n), etaDirichletTerm ε w k) =
      ∑ k ∈ Finset.range n, etaPair ε w k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ (n := 2 * n), ih, Finset.sum_range_succ,
      etaPair_eq_terms]
    ring

private theorem norm_etaDirichletTerm (ε : ℝ) (w : ℂ) (n : ℕ) :
    ‖etaDirichletTerm ε w n‖ =
      Real.exp (-(ε * (n + 1 : ℝ))) * (n + 1 : ℝ) ^ (-w.re) := by
  have h : 0 < (n + 1 : ℝ) := by positivity
  simp only [etaDirichletTerm, etaDampedPower, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos h, Complex.neg_re]

private theorem tendsto_etaDirichletTerm_zero {ε : ℝ} {w : ℂ} (hε : 0 ≤ ε) (hw : 0 < w.re) :
    Tendsto (etaDirichletTerm ε w) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbase : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  apply squeeze_zero (fun n => norm_nonneg _) _ ((tendsto_rpow_neg_atTop hw).comp hbase)
  intro n
  rw [norm_etaDirichletTerm]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε (by positivity))))

private theorem tendsto_sum_etaDirichletTerm {ε : ℝ} {w : ℂ} (hε : 0 ≤ ε) (hw : 0 < w.re) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, etaDirichletTerm ε w k) atTop (𝓝 (etaEps ε w)) := by
  have heven : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (2 * n), etaDirichletTerm ε w k)
      atTop (𝓝 (etaEps ε w)) := by
    simp_rw [sum_etaDirichletTerm_even]
    exact (summable_etaPair hε hw).hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 2*n) tendsto_id
  have hodd : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (2 * n + 1), etaDirichletTerm ε w k)
      atTop (𝓝 (etaEps ε w)) := by
    simp only [Finset.sum_range_succ]
    simpa only [add_zero, Function.comp_def] using heven.add ((tendsto_etaDirichletTerm_zero hε hw).comp h2)
  refine Metric.tendsto_atTop.mpr fun δ hδ => ?_
  obtain ⟨ne, he⟩ := Metric.tendsto_atTop.mp heven δ hδ
  obtain ⟨no, ho⟩ := Metric.tendsto_atTop.mp hodd δ hδ
  refine ⟨2 * max ne no, fun n hn => ?_⟩
  have hne : ne ≤ n / 2 := by omega
  have hno : no ≤ n / 2 := by omega
  by_cases hnEven : n % 2 = 0
  · have heq : n = 2 * (n / 2) := by omega
    simpa only [← heq] using he (n / 2) hne
  · have heq : n = 2 * (n / 2) + 1 := by omega
    simpa only [← heq] using ho (n / 2) hno

/-- The paired Abel sum agrees with the limit of the ordinary ordered
Dirichlet sums, including at zero damping. -/
theorem etaEps_tendsto_dirichlet_sums {ε : ℝ} {w : ℂ} (hε : 0 ≤ ε) (hw : 0 < w.re) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      etaCoeff (k + 1) * (Real.exp (-(ε * (k + 1 : ℝ))) : ℂ) * (k + 1 : ℂ) ^ (-w))
      atTop (𝓝 (etaEps ε w)) := by
  simpa only [etaDirichletTerm_eq] using tendsto_sum_etaDirichletTerm hε hw

private theorem summable_etaDirichletTerm {ε : ℝ} {w : ℂ} (hε : 0 < ε) (hw : 0 < w.re) :
    Summable (etaDirichletTerm ε w) := by
  have hgeom : Summable (fun n : ℕ => Real.exp (-(ε * (n + 1 : ℝ)))) := by
    have h := summable_geometric_of_lt_one (Real.exp_pos (-ε)).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hε))
    refine (h.mul_right (Real.exp (-ε))).congr fun n => ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  refine hgeom.of_norm_bounded fun n => ?_
  rw [norm_etaDirichletTerm]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [show 0 ≤ (n : ℝ) by positivity]) (neg_nonpos.mpr hw.le))

/-- At positive damping the Abel sum is the absolutely convergent
Dirichlet series used by the regularised kernel. -/
theorem etaEps_eq_tsum_dirichlet {ε : ℝ} {w : ℂ} (hε : 0 < ε) (hw : 0 < w.re) :
    etaEps ε w =
      ∑' n : ℕ, etaCoeff (n + 1) * (Real.exp (-(ε * (n + 1 : ℝ))) : ℂ) * (n + 1 : ℂ) ^ (-w) := by
  simp_rw [← etaDirichletTerm_eq]
  exact tendsto_nhds_unique (tendsto_sum_etaDirichletTerm hε.le hw)
    (summable_etaDirichletTerm hε hw).hasSum.tendsto_sum_nat

private theorem differentiable_etaPair (ε : ℝ) (n : ℕ) :
    Differentiable ℂ (fun w => etaPair ε w n) := by
  have h₁ : ((2 * n + 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * n + 1 : ℝ) ≠ 0 by positivity)
  have h₂ : ((2 * n + 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * n + 2 : ℝ) ≠ 0 by positivity)
  simp only [etaPair, etaDampedPower, Complex.cpow_def_of_ne_zero h₁,
    Complex.cpow_def_of_ne_zero h₂]
  fun_prop

/-- For a fixed nonnegative damping the paired sum is holomorphic on the
open right half-plane. -/
theorem differentiableOn_etaEps {ε : ℝ} (hε : 0 ≤ ε) :
    DifferentiableOn ℂ (etaEps ε) {w : ℂ | 0 < w.re} := by
  intro w hw
  have hw₀ : 0 < w.re := hw
  let r := w.re / 2
  have hr : 0 < r := by dsimp [r]; positivity
  let R := ‖w‖ + 1
  let U := {z : ℂ | r < z.re ∧ ‖z‖ < R}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hwU : w ∈ U := ⟨by dsimp [r]; linarith, by dsimp [R]; linarith⟩
  have hbound : Summable (fun n : ℕ => (1 + R) * (n + 1 : ℝ) ^ (-r - 1)) := by
    have h := (Real.summable_nat_rpow (p := -r - 1)).2 (by linarith)
    simpa only [Nat.cast_add, Nat.cast_one] using ((summable_nat_add_iff 1).2 h).mul_left (1 + R)
  have hDiff := Complex.differentiableOn_tsum_of_summable_norm hbound
    (fun n => (differentiable_etaPair ε n).differentiableOn (s := U)) hU
    (fun n z hz => (norm_etaPair_le hr hz.1.le hε n).trans
      (mul_le_mul_of_nonneg_right (by linarith [hz.2.le] : 1 + ‖z‖ ≤ 1 + R) (Real.rpow_nonneg (by positivity) _)))
  exact (hDiff.differentiableAt (hU.mem_nhds hwU)).differentiableWithinAt

/-- On the absolutely convergent half-plane, the undamped eta sum is the
standard alternating zeta factor. -/
theorem eta_eq_zeta_factor {w : ℂ} (hw : 1 < w.re) :
    eta w = (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w := by
  let f : ℕ → ℂ := fun n => (n + 1 : ℂ) ^ (-w)
  have hs : Summable f := by
    have h := (Complex.summable_one_div_nat_cpow.mpr hw)
    simpa only [f, Nat.cast_add, Nat.cast_one, one_div, Complex.cpow_neg] using
      ((summable_nat_add_iff 1).2 h)
  have he : Summable (fun n : ℕ => f (2 * n)) := hs.comp_injective (fun a b hab => by
    change 2 * a = 2 * b at hab
    omega)
  have ho : Summable (fun n : ℕ => f (2 * n + 1)) := hs.comp_injective (fun a b hab => by
    change 2 * a + 1 = 2 * b + 1 at hab
    omega)
  have hz : (∑' n : ℕ, f n) = riemannZeta w := by
    simpa only [f, Complex.cpow_neg, one_div] using (zeta_eq_tsum_one_div_nat_add_one_cpow hw).symm
  have hsum := tsum_even_add_odd he ho
  rw [hz] at hsum
  have hodd : (∑' n : ℕ, f (2 * n + 1)) = (2 : ℂ) ^ (-w) * riemannZeta w := by
    have heq (n : ℕ) : f (2 * n + 1) = (2 : ℂ) ^ (-w) * f n := by
      unfold f
      push_cast
      rw [show (2 : ℂ) * n + 1 + 1 = (2 : ℂ) * ((n + 1 : ℝ) : ℂ) by push_cast; ring]
      simpa only [Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using
        Complex.mul_cpow_ofReal_nonneg (a := 2) (b := (n + 1 : ℝ)) (by norm_num) (by positivity) (-w)
    simp_rw [heq, tsum_mul_left, hz]
  have hp (n : ℕ) : etaPair 0 w n = f (2 * n) - f (2 * n + 1) := by
    have hn₂ : (2 * (n : ℝ) + 2 : ℝ) = (2 * n + 1 : ℕ) + 1 := by push_cast; ring
    have hn₁ : (2 * (n : ℝ) + 1 : ℝ) = (2 * n : ℕ) + 1 := by push_cast; ring
    simp only [etaPair, etaDampedPower, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
    rw [hn₁, hn₂]
    simp [f]
  unfold eta etaEps
  simp_rw [hp]
  rw [he.tsum_sub ho, sub_eq_add_neg (1 : ℂ) w, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0),
    Complex.cpow_one]
  linear_combination hsum - 2 * hodd

private def zetaPoleRemoved : ℂ → ℂ :=
  Function.update (fun w => (w - 1) * riemannZeta w) 1 1

private theorem differentiable_zetaPoleRemoved : Differentiable ℂ zetaPoleRemoved := by
  have hd {z : ℂ} (hz : z ≠ 1) : DifferentiableAt ℂ zetaPoleRemoved z := by
    refine (((differentiableAt_id.sub (differentiableAt_const (1 : ℂ))).mul
      (differentiableAt_riemannZeta hz))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ ({1} : Set ℂ)ᶜ from hz)] with z' hz'
    exact Function.update_of_ne hz' _ _
  intro z
  rcases ne_or_eq z 1 with hz | rfl
  · exact hd hz
  refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (by filter_upwards [self_mem_nhdsWithin] with z hz; exact hd hz) ?_).differentiableAt
  simpa only [zetaPoleRemoved, continuousAt_update_same] using riemannZeta_residue_one

/-- The eta-zeta identity on the positive half-plane away from the zeta pole. -/
theorem eta_eq_zeta_factor_of_re_pos {w : ℂ} (hw : 0 < w.re) (hw₁ : w ≠ 1) :
    eta w = (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w := by
  let U := {z : ℂ | 0 < z.re}
  let f (z : ℂ) := (z - 1) * eta z
  let g (z : ℂ) := (1 - (2 : ℂ) ^ (1 - z)) * zetaPoleRemoved z
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUC : Convex ℝ U := convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear 0
  have hf : AnalyticOnNhd ℂ f U :=
    ((differentiable_id.sub (differentiable_const (1 : ℂ))).differentiableOn.mul
      (differentiableOn_etaEps (ε := 0) le_rfl)).analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ g U := by
    have hpow : Differentiable ℂ (fun z : ℂ => (2 : ℂ) ^ (1 - z)) := by
      simp only [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
      fun_prop
    exact (((differentiable_const (1 : ℂ)).sub hpow).mul differentiable_zetaPoleRemoved)
      |>.differentiableOn |>.analyticOnNhd hU
  have h2 : (2 : ℂ) ∈ U := by norm_num [U]
  have hgt : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), 1 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have heq : f =ᶠ[𝓝 (2 : ℂ)] g := hgt.mono fun z hz => by
    have hz₁ : z ≠ 1 := by rintro rfl; simp at hz
    simp only [f, g, zetaPoleRemoved, Function.update_of_ne hz₁, eta_eq_zeta_factor hz]
    ring
  have h := hf.eqOn_of_preconnected_of_eventuallyEq hg hUC.isPreconnected h2 heq hw
  change (w - 1) * eta w = ((1 - (2 : ℂ) ^ (1 - w)) * zetaPoleRemoved w) at h
  rw [zetaPoleRemoved, Function.update_of_ne hw₁, ← mul_left_comm] at h
  exact mul_left_cancel₀ (sub_ne_zero.mpr hw₁) h

end BandCollapse
