import CertificateLog
import CertificateTwinPrime

/-! # Machine-checked threshold intervals for the three numerical witnesses -/
set_option autoImplicit false
namespace BandCollapse

/-- Squaring the threshold removes both square roots without changing
the scale of the logarithm. -/
theorem deltaN_sq {N : ℕ} (hN : 1<N) :
    deltaN N ^ 2 = singularSeries N/N*(Real.log (N:ℝ))^3 := by
  have hn : 1<(N:ℝ) := by exact_mod_cast hN
  have hl := Real.log_pos hn
  rw [deltaN,mul_pow,Real.sq_sqrt (div_nonneg singularSeries_pos'.le (Nat.cast_nonneg N)),
    Real.rpow_div_two_eq_sqrt 3 hl.le]
  have h : (Real.sqrt (Real.log (N:ℝ)))^(3:ℝ) = Real.sqrt (Real.log (N:ℝ))^3 := by norm_cast
  rw [h,← pow_mul, mul_comm (3:ℕ) 2,pow_mul,Real.sq_sqrt hl.le]

/-- Two-sided interval test for N=2p. Its rational endpoints and all
sign conditions are checked separately from the analytic bounds. -/
private theorem deltaN_enclose_semiprime {p N : ℕ} (hp : p.Prime) (hp2 : 2<p) (he : 2*p=N)
    {cl cu a b l u : ℚ} (hC : twinPrimeConstant ∈ Set.Icc (cl:ℝ) (cu:ℝ))
    (hlog : Real.log (N:ℝ) ∈ Set.Icc (a:ℝ) (b:ℝ))
    (hcl : 0≤cl) (ha : 0≤a) (hl : 0≤l) (hu : 0≤u)
    (hL : l^2 ≤ (2*cl*((p-1:ℚ)/(p-2))/N)*a^3)
    (hU : (2*cu*((p-1:ℚ)/(p-2))/N)*b^3 ≤ u^2) :
    deltaN N ∈ Set.Icc (l:ℝ) (u:ℝ) := by
  have hN : 1<N := by omega
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hpR : 2<(p:ℝ) := by exact_mod_cast hp2
  have hpos : 0≤((p:ℝ)-1)/((p:ℝ)-2) := div_nonneg (by linarith) (by linarith)
  have hA : 0≤(a:ℝ) := by exact_mod_cast ha
  have hC0 : 0≤(cl:ℝ) := by exact_mod_cast hcl
  have hlogpos := hA.trans hlog.1
  have de : 0≤deltaN N := by unfold deltaN; positivity
  have hS := singularSeries_two_mul_prime hp (by omega : p≠2)
  rw [he] at hS
  let W := fun c : ℝ => 2*c*(((p:ℝ)-1)/((p:ℝ)-2))/N
  have hW : Monotone W := fun c d h => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) hpos) hn.le
  have hW0 (c : ℝ) (hc : 0≤c) : 0≤W c := div_nonneg (mul_nonneg (by positivity) hpos) hn.le
  have hsq : deltaN N^2 = W twinPrimeConstant*(Real.log (N:ℝ))^3 := by rw [deltaN_sq hN,hS]
  have dL : (l:ℝ)^2 ≤ W cl*(a:ℝ)^3 := by dsimp [W]; exact_mod_cast hL
  have dU : W cu*(b:ℝ)^3 ≤ (u:ℝ)^2 := by dsimp [W]; exact_mod_cast hU
  have L := dL.trans (mul_le_mul (hW hC.1) (pow_le_pow_left₀ hA hlog.1 3) (by positivity) (hW0 _ twinPrimeConstant_pos.le))
  have U := (mul_le_mul (hW hC.2) (pow_le_pow_left₀ hlogpos hlog.2 3)
    (pow_nonneg hlogpos _) (hW0 _ (twinPrimeConstant_pos.le.trans hC.2))).trans dU
  rw [← hsq] at L U
  exact ⟨(sq_le_sq₀ (by exact_mod_cast hl) de).mp L,(sq_le_sq₀ de (by exact_mod_cast hu)).mp U⟩

theorem deltaN_90014_enclosure :
    deltaN 90014 ∈ Set.Icc (0.147566609083:ℝ) 0.147566682868 := by
  exact_mod_cast deltaN_enclose_semiprime (by norm_num : Nat.Prime 45007) (by decide +kernel) (by decide : 2*45007=90014)
    (cl := 0.66016167) (cu := 0.66016184) (l := 0.147566609083) (u := 0.147566682868) twin_constant_certificate
    (a := 11.407720492770) (b := 11.407720492771)
    (by exact_mod_cast log_90014_enclosure)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem deltaN_90026_enclosure :
    deltaN 90026 ∈ Set.Icc (0.147559360001:ℝ) 0.147559433781 := by
  exact_mod_cast deltaN_enclose_semiprime (by norm_num : Nat.Prime 45013) (by decide +kernel) (by decide : 2*45013=90026)
    (cl := 0.66016167) (cu := 0.66016184) (l := 0.147559360001) (u := 0.147559433781) twin_constant_certificate
    (a := 11.407853796480) (b := 11.407853796481)
    (by exact_mod_cast log_90026_enclosure)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem deltaN_40022_enclosure :
    deltaN 40022 ∈ Set.Icc (0.198146863703:ℝ) 0.198146962778 := by
  exact_mod_cast deltaN_enclose_semiprime (by norm_num : Nat.Prime 20011) (by decide +kernel) (by decide : 2*20011=40022)
    (cl := 0.66016167) (cu := 0.66016184) (l := 0.198146863703) (u := 0.198146962778) twin_constant_certificate
    (a := 10.597184581901) (b := 10.597184581902)
    (by exact_mod_cast log_40022_enclosure)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end BandCollapse
