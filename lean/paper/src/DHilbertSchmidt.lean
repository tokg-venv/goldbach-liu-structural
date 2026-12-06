import ContourKernelHS
import PoissonLocalisation

/-! # Dirichlet expansion of the squared D kernel on two contour lines -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology FourierTransform
namespace BandCollapse

/-- The positive Dirichlet weight for a fixed pair of real parts with sum d. -/
def dHSWeight (N : ℕ) (d : ℝ) (n : ℕ) : ℝ := diagCoeff N n * (n:ℝ)^(-(1+d))

private theorem dHSWeight_nonneg (N : ℕ) (d : ℝ) (n : ℕ) : 0 ≤ dHSWeight N d n :=
  mul_nonneg (by unfold diagCoeff; split <;> positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem summable_dHSWeight (N : ℕ) {d : ℝ} (hd : 0 < d) : Summable (dHSWeight N d) :=
  summable_DNmajorant hd

private def phase (L t : ℝ) : ℂ := Complex.exp (↑(-L*t)*Complex.I)

private theorem norm_phase (L t : ℝ) : ‖phase L t‖ = 1 := by simp [phase,Complex.norm_exp,Complex.mul_re]

private theorem DN_on_lines_eq (N : ℕ) (σ τ t u : ℝ) :
    DN N (onLine σ t + starRingEnd ℂ (onLine τ u)) =
    ∑' n : ℕ, (dHSWeight N (σ+τ) n : ℂ)*phase (Real.log n) (t-u) := by
  rw [DN_eq_tsum_nat]
  apply tsum_congr; intro n
  rw [← diagCoeff_cast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dHSWeight,diagCoeff]
  have he : 1+(onLine σ t + starRingEnd ℂ (onLine τ u)) =
      (((1+(σ+τ):ℝ):ℂ) + ((t-u:ℝ):ℂ)*Complex.I) := by
    simp [onLine]; ring
  rw [he,cpow_line_eq _ _ hn]
  unfold phase dHSWeight
  simp only [Complex.ofReal_mul,Complex.ofReal_cpow (Nat.cast_nonneg n),Complex.ofReal_natCast,
    Complex.ofReal_neg]
  rw [mul_assoc]
  congr 1
  congr 1
  congr 1
  push_cast
  ring

private theorem dHS_phase_expansion {N : ℕ} {σ τ : ℝ} (h : 0 < σ+τ) (t u : ℝ) :
    ((‖DN N (onLine σ t + starRingEnd ℂ (onLine τ u))‖^2 : ℝ):ℂ) =
    ∑' p : ℕ × ℕ, (dHSWeight N (σ+τ) p.1 * dHSWeight N (σ+τ) p.2 : ℝ) *
      phase (Real.log p.1 - Real.log p.2) t * phase (-(Real.log p.1 - Real.log p.2)) u := by
  let c := dHSWeight N (σ+τ)
  let f := fun n : ℕ => (c n : ℂ)*phase (Real.log n) (t-u)
  have hf : Summable (fun n => ‖f n‖) := by
    simpa only [f,c,norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_of_nonneg (dHSWeight_nonneg _ _ _)]
      using summable_dHSWeight N h
  have hg : Summable (fun n => ‖starRingEnd ℂ (f n)‖) := by simpa only [Complex.norm_conj] using hf
  rw [Complex.sq_norm,← Complex.mul_conj,DN_on_lines_eq]
  change (∑' n, f n) * starRingEnd ℂ (∑' n, f n) = _
  rw [Complex.conj_tsum,tsum_mul_tsum_of_summable_norm hf hg]
  apply tsum_congr; intro p
  have four (a b x y : ℂ) : (a*x)*(b*y) = (a*b)*(x*y) := by ring
  change f p.1 * starRingEnd ℂ (f p.2) = (↑(c p.1 * c p.2) : ℂ) * _ * _
  simp only [f,phase,map_mul,Complex.conj_ofReal, ← Complex.exp_conj,Complex.conj_I,Complex.ofReal_mul]
  rw [four, mul_assoc ((c p.1:ℂ) * (c p.2:ℂ)) (Complex.exp _) (Complex.exp _),
    ← Complex.exp_add,← Complex.exp_add]
  congr 2
  push_cast
  ring

private def poissWeight (σ t : ℝ) := ((1+σ)^2+t^2)⁻¹

private theorem norm_poissonOsc (σ L t : ℝ) : ‖poissonOsc σ L t‖ = poissWeight σ t := by
  change ‖phase L t * (poissWeight σ t : ℂ)‖ = _
  rw [norm_mul,norm_phase,one_mul,Complex.norm_real,Real.norm_of_nonneg (by unfold poissWeight; positivity)]

private theorem norm_Dkernel_sq (N : ℕ) (σ τ t u : ℝ) :
    ‖DkernelC N (onLine σ t) (onLine τ u)‖^2 =
      ‖DN N (onLine σ t+starRingEnd ℂ (onLine τ u))‖^2 * (poissWeight σ t * poissWeight τ u) := by
  have ht (a x : ℝ) : (‖1+onLine a x‖^2)⁻¹ = poissWeight a x := by
    rw [← inv_pow, ← norm_inv]
    simpa only [onLine,add_assoc,poissWeight] using (norm_sq_inv_line (sigma := a) (t := x))
  have hz : ‖1+starRingEnd ℂ (onLine τ u)‖ = ‖1+onLine τ u‖ := by
    rw [← map_one (starRingEnd ℂ),← map_add,Complex.norm_conj,map_one]
  rw [DkernelC,norm_div,norm_neg,norm_mul,hz,div_pow,mul_pow,div_eq_mul_inv,mul_inv_rev,ht,ht,mul_comm (poissWeight τ u)]

/-- Exact factorisation of a D Hilbert–Schmidt integral on two vertical
lines. Both time windows may be chosen freely, including the complete lines.
The second frequency has the opposite sign before symmetry of the windows. -/
theorem dHS_factor_on_sets (N : ℕ) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (A B : Set ℝ) :
    ((∫ p : ℝ × ℝ, ‖DkernelC N (onLine σ p.1) (onLine τ p.2)‖^2
        ∂(volume.restrict A).prod (volume.restrict B) : ℝ) : ℂ) =
    ∑' p : ℕ × ℕ, (↑(dHSWeight N (σ+τ) p.1 * dHSWeight N (σ+τ) p.2) : ℂ) *
      (∫ t in A, poissonOsc σ (Real.log p.1 - Real.log p.2) t) *
      (∫ u in B, poissonOsc τ (-(Real.log p.1 - Real.log p.2)) u) := by
  let μ := (volume.restrict A).prod (volume.restrict B)
  let c := dHSWeight N (σ+τ)
  let L := fun p : ℕ × ℕ => Real.log p.1 - Real.log p.2
  let F := fun (p : ℕ × ℕ) (z : ℝ × ℝ) => (↑(c p.1*c p.2) : ℂ) *
    (poissonOsc σ (L p) z.1 * poissonOsc τ (-(L p)) z.2)
  have hi (p : ℕ × ℕ) : Integrable (F p) μ :=
    (((integrable_poissonOsc (by linarith : 0<1+σ) (L p)).integrableOn (s := A)).mul_prod
      ((integrable_poissonOsc (by linarith : 0<1+τ) (-(L p))).integrableOn (s := B))).const_mul _
  have hcn (n : ℕ) : 0 ≤ c n := dHSWeight_nonneg _ _ _
  have hs : Summable (fun p : ℕ × ℕ => c p.1*c p.2) := by
    have hh : Summable (fun n => ‖c n‖) := by simpa only [Real.norm_of_nonneg (hcn _)] using summable_dHSWeight N (by linarith : 0<σ+τ)
    exact summable_mul_of_summable_norm hh hh
  have hnorm (p : ℕ × ℕ) (z : ℝ × ℝ) : ‖F p z‖ = (c p.1*c p.2)*(poissWeight σ z.1 * poissWeight τ z.2) := by
    simp only [F,norm_mul,Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hcn _) (hcn _)),norm_poissonOsc]
  have hsum : Summable (fun p => ∫ z, ‖F p z‖ ∂μ) := by
    simp_rw [hnorm,integral_const_mul]
    apply hs.mul_right
  have href (p : ℕ × ℕ) : ∫ z, F p z ∂μ = (↑(c p.1*c p.2) : ℂ) *
      (∫ t in A, poissonOsc σ (L p) t) * ∫ u in B, poissonOsc τ (-(L p)) u := by
    dsimp only [F,μ]
    rw [integral_const_mul,integral_prod_mul,mul_assoc]
  rw [← integral_complex_ofReal]
  calc _ = ∫ z, (∑' p, F p z) ∂μ := by
          apply integral_congr_ae; filter_upwards with z
          rw [norm_Dkernel_sq,Complex.ofReal_mul,dHS_phase_expansion (by linarith : 0<σ+τ),
            ← tsum_mul_right]
          apply tsum_congr; intro p
          change ((↑(c p.1*c p.2) : ℂ) * phase (L p) z.1 * phase (-(L p)) z.2) *
            ↑(poissWeight σ z.1 * poissWeight τ z.2) = _
          change _ = (↑(c p.1*c p.2) : ℂ)*((phase (L p) z.1 * ↑(poissWeight σ z.1)) *
            (phase (-(L p)) z.2 * ↑(poissWeight τ z.2)))
          rw [Complex.ofReal_mul (poissWeight σ z.1)]
          ring
       _ = ∑' p, ∫ z, F p z ∂μ := (integral_tsum_of_summable_integral_norm hi hsum).symm
       _ = _ := tsum_congr href

/-- The truncated Poisson coefficient has the same value at opposite frequencies. -/
theorem truncated_poissonOsc_even (σ L T : ℝ) :
    (∫ u in -T..T, poissonOsc σ (-L) u) = ∫ u in -T..T, poissonOsc σ L u := by
  have he : (fun u => poissonOsc σ (-L) u) = fun u => poissonOsc σ L (-u) := by
    funext u
    simp [poissonOsc]
  rw [he,intervalIntegral.integral_comp_neg,neg_neg]

/-- Theorem 4.1 with a finite common truncation on both contour lines and in
both Poisson factors. -/
theorem dHS_factor_truncated (N : ℕ) {σ τ T : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hT : 0 ≤ T) :
    let I := Set.Ioc (-T) T
    ((∫ z : ℝ × ℝ, ‖DkernelC N (onLine σ z.1) (onLine τ z.2)‖^2
        ∂(volume.restrict I).prod (volume.restrict I) : ℝ) : ℂ) =
    ∑' p : ℕ × ℕ, (↑(dHSWeight N (σ+τ) p.1*dHSWeight N (σ+τ) p.2) : ℂ) *
      (∫ t in -T..T, poissonOsc σ (Real.log p.1-Real.log p.2) t) *
      (∫ t in -T..T, poissonOsc τ (Real.log p.1-Real.log p.2) t) := by
  dsimp only
  rw [dHS_factor_on_sets N hσ hτ]
  refine tsum_congr fun p => ?_
  have h := truncated_poissonOsc_even τ (Real.log p.1-Real.log p.2) T
  simp only [intervalIntegral.integral_of_le (neg_le_self hT)] at h ⊢
  rw [h]

/-- The exact squared Hilbert–Schmidt norm for a complete pair of lines,
with each Poisson coefficient evaluated at the logarithmic frequency. -/
theorem dHS_factor_complete_lines (N : ℕ) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    ((∫ z : ℝ × ℝ, ‖DkernelC N (onLine σ z.1) (onLine τ z.2)‖^2 ∂volume.prod volume : ℝ) : ℂ) =
    ∑' p : ℕ × ℕ, (↑(dHSWeight N (σ+τ) p.1*dHSWeight N (σ+τ) p.2) : ℂ) *
      ((Real.pi/(1+σ)*Real.exp (-(1+σ)*|Real.log p.1-Real.log p.2|) : ℝ) : ℂ) *
      ((Real.pi/(1+τ)*Real.exp (-(1+τ)*|Real.log p.1-Real.log p.2|) : ℝ) : ℂ) := by
  simpa only [Measure.restrict_univ,integral_poissonOsc (by linarith : 0<1+σ),
    integral_poissonOsc (by linarith : 0<1+τ),abs_neg] using
    dHS_factor_on_sets N hσ hτ Set.univ Set.univ

end BandCollapse
