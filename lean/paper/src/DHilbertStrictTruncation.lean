import DHilbertLocalisation

/-! # A finite square omits strictly positive Hilbert–Schmidt mass -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ArithmeticFunction
namespace BandCollapse

/-- On the common-height diagonal all Dirichlet phases cancel. At every positive
modulus a prime exceeding the modulus gives a strictly positive term. -/
theorem DkernelC_equal_height_ne_zero {N : ℕ} (hN : 0<N) {σ τ : ℝ} (hσ : 0<σ)
    (hτ : 0<τ) (t : ℝ) : DkernelC N (onLine σ t) (onLine τ t) ≠ 0 := by
  let c := dHSWeight N (σ+τ)
  have nn (n) : 0 ≤ c n := mul_nonneg (diagCoeff_nonneg _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hs : Summable c := summable_DNmajorant (by linarith : 0<σ+τ)
  obtain ⟨p,large,prime⟩ := Nat.exists_infinite_primes (N+1)
  have cop : p.Coprime N := prime.coprime_iff_not_dvd.mpr (fun dvd => by
    have := Nat.le_of_dvd hN dvd
    omega)
  have cp : 0<c p := by
    dsimp [c,dHSWeight,diagCoeff]
    rw [ite_eq_left cop,vonMangoldt_apply_prime prime]
    exact mul_pos (sq_pos_of_pos (Real.log_pos (by exact_mod_cast prime.one_lt)))
      (Real.rpow_pos_of_pos (by exact_mod_cast prime.pos) _)
  have lower := hs.sum_le_tsum ({p} : Finset ℕ) (fun i _ => nn i)
  have pos : 0 < ∑' n, c n := cp.trans_le (by simpa using lower)
  have val : DN N (onLine σ t + starRingEnd ℂ (onLine τ t)) = ((∑' n, c n : ℝ):ℂ) := by
    have arg : onLine σ t + starRingEnd ℂ (onLine τ t) = ((σ+τ:ℝ):ℂ) := by
      apply Complex.ext <;> simp [onLine]
    rw [arg,DN_eq_tsum_nat,Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [← diagCoeff_cast]
    dsimp only [c,dHSWeight]
    rw [Complex.ofReal_mul,Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    rfl
  have den : 1+starRingEnd ℂ (onLine τ t) ≠ 0 := by
    simpa only [map_add,map_one,map_ne_zero] using
      ((map_ne_zero (starRingEnd ℂ)).mpr (one_add_onLine_ne hτ.le t))
  unfold DkernelC
  rw [val]
  exact div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr pos.ne'))
    (mul_ne_zero (one_add_onLine_ne hσ.le _) den)

/-- The finite Poisson factors of Section 4 cannot equal the full-line functional
at any finite contour height. The discrepancy is strict for every positive modulus. -/
theorem dHS_finite_square_lt_complete {N : ℕ} (hN : 0<N) {σ τ : ℝ}
    (hσ : 0<σ) (hτ : 0<τ) (T : ℝ) :
    let I := Set.Ioc (-T) T
    (∫ z : ℝ × ℝ, ‖DkernelC N (onLine σ z.1) (onLine τ z.2)‖^2
      ∂(volume.restrict I).prod (volume.restrict I)) <
    (∫ z : ℝ × ℝ, ‖DkernelC N (onLine σ z.1) (onLine τ z.2)‖^2 ∂volume.prod volume) := by
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let I := Set.Ioc (-T) T
  let B := I ×ˢ I
  let F := fun z : ℝ × ℝ => ‖DkernelC N (onLine σ z.1) (onLine τ z.2)‖^2
  have hB : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Ioc
  have cont : Continuous F := by
    have H := (continuousOn_DN N).comp_continuous
      (show Continuous (fun p : ℝ × ℝ => onLine σ p.1 + starRingEnd ℂ (onLine τ p.2)) by unfold onLine; fun_prop)
      (fun p => by change 0 < (onLine σ p.1 + starRingEnd ℂ (onLine τ p.2)).re; simp [onLine]; linarith)
    have D (p : ℝ × ℝ) : 1+starRingEnd ℂ (onLine τ p.2) ≠ 0 := by
      simpa only [map_add,map_one,map_ne_zero] using ((map_ne_zero (starRingEnd ℂ)).mpr (one_add_onLine_ne hτ.le p.2))
    exact (H.neg.div (by unfold onLine; fun_prop) (fun p => mul_ne_zero (one_add_onLine_ne hσ.le _) (D p))).norm.pow 2
  have pos (z) : 0≤F z := sq_nonneg _
  have mem := memLp_DkernelC_two (N:=N) hσ hτ
  have integ : Integrable F μ := (memLp_two_iff_integrable_sq_norm mem.aestronglyMeasurable).1 mem
  have U : IsOpen ({z : ℝ × ℝ | T < z.1} ∩ Function.support F) := (isOpen_lt continuous_const (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).inter cont.isOpen_support
  have meas : 0 < μ ({z : ℝ × ℝ | T < z.1} ∩ Function.support F) := by
    apply U.measure_pos μ
    refine ⟨(T+1,T+1),by change T<T+1; linarith,?_⟩
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (DkernelC_equal_height_ne_zero hN hσ hτ _))
  have loss : 0 < ∫ z in Bᶜ, F z ∂μ := by
    apply (integral_pos_iff_support_of_nonneg pos integ.integrableOn).2
    rw [Measure.restrict_apply cont.isOpen_support.measurableSet]
    apply meas.trans_le (measure_mono _)
    intro z hz
    exact ⟨hz.2,fun hb => (not_le.mpr hz.1) hb.1.2⟩
  dsimp only
  rw [Measure.prod_restrict]
  change (∫ z in B, F z ∂μ) < ∫ z, F z ∂μ
  linarith only [integral_add_compl hB integ,loss]

/-- With the original finite Poisson coefficients on the right of (4.1),
the full-line squared norm on the left makes the printed equality false. -/
theorem dHS_finite_factors_ne_full {N : ℕ} (hN : 0<N) {σ τ T : ℝ}
    (hσ : 0<σ) (hτ : 0<τ) (hT : 0≤T) :
    (∑' p : ℕ × ℕ, (↑(dHSWeight N (σ+τ) p.1*dHSWeight N (σ+τ) p.2) : ℂ) *
      (∫ t in -T..T, poissonOsc σ (Real.log p.1-Real.log p.2) t) *
      (∫ t in -T..T, poissonOsc τ (Real.log p.1-Real.log p.2) t)) ≠
      ((∫ z : ℝ × ℝ, ‖DkernelC N (onLine σ z.1) (onLine τ z.2)‖^2 ∂volume.prod volume : ℝ):ℂ) := by
  rw [←dHS_factor_truncated N hσ hτ hT]
  intro he
  exact (ne_of_lt (dHS_finite_square_lt_complete hN hσ hτ T)) (Complex.ofReal_injective he)

end BandCollapse
