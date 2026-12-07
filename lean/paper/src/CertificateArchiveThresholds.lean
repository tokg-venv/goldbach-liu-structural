import CertificateThresholds

/-! # Twelve-decimal threshold endpoints for the three archived moduli -/
set_option autoImplicit false
namespace BandCollapse

/-- An explicit finite singular-series factor and log enclosure suffice
to verify both proposed endpoints by rational comparisons of squares. -/
private theorem threshold_of_factor {N : ℕ} (hn : 1<N) {f a b l u : ℚ} (hf : 0≤f)
    (factor : singularSeries N=2*twinPrimeConstant*(f:ℝ))
    (logBounds : Real.log (N:ℝ) ∈ Set.Icc (a:ℝ) (b:ℝ)) (ha : 0≤a) (hu : 0≤u)
    (left : l^2 ≤ 2*(66016167/100000000)*f/N*a^3) (right : 2*(66016184/100000000)*f/N*b^3 ≤ u^2) :
    deltaN N ∈ Set.Icc (l:ℝ) (u:ℝ) := by
  have eqn := deltaN_sq hn
  rw [factor] at eqn
  have fn := (Rat.cast_nonneg (K:=ℝ)).mpr hf
  have ap := (Rat.cast_nonneg (K:=ℝ)).mpr ha
  have lp := ap.trans logBounds.1
  have hp : 0 ≤ deltaN N := by unfold deltaN; positivity
  let W := fun c : ℝ => 2*c*(f:ℝ)/(N:ℝ)
  have mono : Monotone W := fun _ _ h => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) fn) (Nat.cast_nonneg _)
  have nonneg (c : ℝ) (hc : 0≤c) : 0≤W c := div_nonneg (mul_nonneg (by positivity) fn) (Nat.cast_nonneg _)
  have cl : (66016167/100000000:ℝ) ≤ twinPrimeConstant := by
    exact (show (66016167/100000000:ℝ) = 0.66016167 by norm_num).le.trans twin_constant_certificate.1
  have cu : twinPrimeConstant ≤ (66016184/100000000:ℝ) := by
    exact twin_constant_certificate.2.trans (show (0.66016184:ℝ) = 66016184/100000000 by norm_num).le
  have cmpL : (l:ℝ)^2 ≤ deltaN N^2 := by
    rw [eqn]
    calc
      _ ≤ 2*(66016167/100000000)*(f:ℝ)/N*(a:ℝ)^3 := by
        have cast := (Rat.cast_le (K:=ℝ)).mpr left
        push_cast at cast
        exact cast
      _ ≤ _ := mul_le_mul (mono cl) (pow_le_pow_left₀ ap logBounds.1 3)
        (pow_nonneg ap _) (nonneg _ twinPrimeConstant_pos.le)
  have cmpU : deltaN N^2 ≤ (u:ℝ)^2 := by
    rw [eqn]
    calc
      _ ≤ 2*(66016184/100000000)*(f:ℝ)/N*(b:ℝ)^3 := mul_le_mul (mono cu)
        (pow_le_pow_left₀ lp logBounds.2 3) (pow_nonneg lp _) (nonneg _ (by norm_num))
      _ ≤ _ := by
        have cast := (Rat.cast_le (K:=ℝ)).mpr right
        push_cast at cast
        exact cast
  exact ⟨le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) hp cmpL,
    le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Rat.cast_nonneg.mpr hu) cmpU⟩

theorem deltaN_90014_archive : deltaN 90014 ∈ Set.Icc (0.147566661566:ℝ) 0.147566680567 := by
  apply threshold_of_factor (N:=90014) (f:=(45006:ℚ)/45005)
    (a:=11.407720492770) (b:=11.407720492771) (l:=0.147566661566) (u:=0.147566680567) (by decide) (by decide +kernel)
  · simpa only [Nat.reduceMul,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat,
      show (45007:ℝ)-1=45006 by norm_num,show (45007:ℝ)-2=45005 by norm_num] using
      singularSeries_two_mul_prime (by norm_num : Nat.Prime 45007) (by decide : 45007≠2)
  · exact_mod_cast log_90014_enclosure
  all_goals decide +kernel

theorem deltaN_90026_archive : deltaN 90026 ∈ Set.Icc (0.147559412480:ℝ) 0.147559431480 := by
  apply threshold_of_factor (N:=90026) (f:=(45012:ℚ)/45011)
    (a:=11.407853796480) (b:=11.407853796481) (l:=0.147559412480) (u:=0.147559431480) (by decide) (by decide +kernel)
  · simpa only [Nat.reduceMul,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat,
      show (45013:ℝ)-1=45012 by norm_num,show (45013:ℝ)-2=45011 by norm_num] using
      singularSeries_two_mul_prime (by norm_num : Nat.Prime 45013) (by decide : 45013≠2)
  · exact_mod_cast log_90026_enclosure
  all_goals decide +kernel

theorem deltaN_40022_archive : deltaN 40022 ∈ Set.Icc (0.198146934174:ℝ) 0.198146959688 := by
  apply threshold_of_factor (N:=40022) (f:=(20010:ℚ)/20009)
    (a:=10.597184581901) (b:=10.597184581902) (l:=0.198146934174) (u:=0.198146959688) (by decide) (by decide +kernel)
  · simpa only [Nat.reduceMul,Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat,
      show (20011:ℝ)-1=20010 by norm_num,show (20011:ℝ)-2=20009 by norm_num] using
      singularSeries_two_mul_prime (by norm_num : Nat.Prime 20011) (by decide : 20011≠2)
  · exact_mod_cast log_40022_enclosure
  all_goals decide +kernel

end BandCollapse
