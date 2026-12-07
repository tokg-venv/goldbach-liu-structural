import LiLiuExactWidth

/-! # The largest pointwise profile allowed by the original width hypothesis -/

set_option autoImplicit false
noncomputable section
open ConditionalGoldbach
namespace BandCollapse

/-- The quarter-width cap from admissibility and the exact endpoint of the original
spectral strip determine this profile. It is set to one at the finitely many ineligible
small moduli so that positivity is global. -/
def largestLiLiuProfile (N : ℕ) : ℝ :=
  if h : 4≤N ∧ alpha N<beta then
    letI : NeZero N := ⟨by omega⟩
    Real.sqrt (min (1/4) (spectralWidthFromBound N ‖residualOperator h.2 N‖) *
      ((N:ℝ)*ConditionalGoldbach.singularSeries N)/(Real.log N)^3)
  else 1

/-- This profile is positive and attains the largest allowed spectral width
at each eligible modulus, whether or not its values grow along the even integers. -/
theorem largestLiLiuProfile_at {N : ℕ} [NeZero N] (four : 4≤N) (ha : alpha N<beta) :
    let w := spectralWidthFromBound N ‖residualOperator ha N‖
    0 < largestLiLiuProfile N ∧ zeroFreeWidth N largestLiLiuProfile = min (1/4) w ∧
      SpectralZeroFree N (alpha N) ha (zeroFreeWidth N largestLiLiuProfile) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hl := Real.log_pos (by exact_mod_cast (show 1<N by omega) : (1:ℝ)<N)
  have ha0 : 0<alpha N := one_div_pos.mpr hl
  have δ := spectralScale_pos N hn (ConditionalGoldbach.singularSeries_pos N) hl
  let M := ‖residualOperator ha N‖
  have hM : 0<M := norm_pos_iff.mpr (original_residualOperator_ne_zero four ha0 ha)
  let w := spectralWidthFromBound N M
  have hw : 0<w := by
    have ratio := div_pos (sq_pos_of_pos δ) (sq_pos_of_pos hM)
    have root : Real.sqrt (1-spectralScale N^2/M^2)<1 := (Real.sqrt_lt' zero_lt_one).2 (by linarith)
    dsimp only [w,spectralWidthFromBound]
    linarith
  let η := min (1/4) w
  let scale := (N:ℝ)*ConditionalGoldbach.singularSeries N
  have se : 0<scale := mul_pos hn (ConditionalGoldbach.singularSeries_pos N)
  have ep : 0<η := lt_min (by norm_num) hw
  have rad : 0<η*scale/Real.log N^3 := div_pos (mul_pos ep se) (pow_pos hl _)
  have form : largestLiLiuProfile N = Real.sqrt (η*scale/Real.log N^3) := by
    simp only [largestLiLiuProfile,dite_eq_left (And.intro four ha)]
    rfl
  have eq : zeroFreeWidth N largestLiLiuProfile = η := by
    change largestLiLiuProfile N^2*Real.log N^3/scale = η
    rw [form,Real.sq_sqrt rad.le]
    field_simp [hl.ne',se.ne']
  exact ⟨form.symm ▸ Real.sqrt_pos.mpr rad,eq,
    (original_zeroFree_exact_width four ha0 ha).2 _ |>.2 (eq.trans_le (min_le_right _ _))⟩

/-- For a nonnegative proposed height, both original pointwise constraints hold
if and only if the height does not exceed the largest profile. -/
theorem liLiu_pointwise_iff_le_largest {N : ℕ} [NeZero N] (four : 4≤N) (ha : alpha N<beta)
    (h : ℕ → ℝ) (hnn : 0≤h N) :
    (zeroFreeWidth N h ≤ 1/4 ∧ SpectralZeroFree N (alpha N) ha (zeroFreeWidth N h)) ↔
      h N ≤ largestLiLiuProfile N := by
  obtain ⟨hp,eq,_⟩ := largestLiLiuProfile_at four ha
  have hl := Real.log_pos (by exact_mod_cast (show 1<N by omega) : (1:ℝ)<N)
  have pos : 0<(N:ℝ)*ConditionalGoldbach.singularSeries N :=
    mul_pos (by exact_mod_cast (show 0<N by omega)) (ConditionalGoldbach.singularSeries_pos N)
  rw [(original_zeroFree_exact_width (a:=alpha N) four (one_div_pos.mpr hl) ha).2,←le_min_iff,←eq]
  unfold zeroFreeWidth
  rw [div_le_div_iff_of_pos_right pos,mul_le_mul_iff_left₀ (pow_pos hl 3),sq_le_sq₀ hnn hp.le]

/-- Positivity holds throughout the original admissibility domain, including the
small moduli at which the strip is ineligible. -/
theorem largestLiLiuProfile_pos (N : ℕ) : 0<largestLiLiuProfile N := by
  by_cases h : 4≤N ∧ alpha N<beta
  · let inst : NeZero N := ⟨by omega⟩
    exact (largestLiLiuProfile_at h.1 h.2).1
  · simp [largestLiLiuProfile,h]

/-- A prescribed profile satisfies the original hypothesis exactly when it is
positive on the prescribed domain, grows on the evens and eventually lies below
the maximal profile. The assertion uses the audited GRH realization. -/
theorem liLiu_hypothesisS_iff_largest (h : ℕ → ℝ) :
    HypothesisS h ↔
      (∀ N, Even N → 4≤N → 0<h N) ∧ EvenTendstoInfinity h ∧
        EvenEventually (fun N => h N ≤ largestLiLiuProfile N) := by
  constructor
  · intro hs
    obtain ⟨K,ready⟩ := (hs.1.2.2.and hs.2).and evenEventually_large
    refine ⟨hs.1.1,hs.1.2.1,K,fun N hn even => ?_⟩
    obtain ⟨⟨cap,strip⟩,big⟩ := ready N hn even
    obtain ⟨four,_,ha⟩ := large_parameters big
    let inst : NeZero N := ⟨by omega⟩
    exact (liLiu_pointwise_iff_le_largest four ha h (hs.1.1 N even four).le).1
      ⟨cap,strip (GoldbachSpectral435.Unconditional.local_GRH N) inst ha⟩
  · rintro ⟨hp,hlim,hbound⟩
    obtain ⟨K,ready⟩ := hbound.and evenEventually_large
    have both (N) (hn : K≤N) (even : Even N) :
        zeroFreeWidth N h ≤ 1/4 ∧ (∀ (_ : NeZero N) (ha : alpha N<beta),
        SpectralZeroFree N (alpha N) ha (zeroFreeWidth N h)) := by
      obtain ⟨bound,big⟩ := ready N hn even
      obtain ⟨four,_,ha⟩ := large_parameters big
      let inst : NeZero N := ⟨by omega⟩
      obtain ⟨cap,strip⟩ := (liLiu_pointwise_iff_le_largest four ha h (hp N even four).le).2 bound
      exact ⟨cap,fun _ _ => strip⟩
    exact ⟨⟨hp,hlim,K,fun N hn he => (both N hn he).1⟩,K,fun N hn he _ => (both N hn he).2⟩

/-- Existence in (S) is equivalent to divergence of this single explicit
profile. Whenever any width works, the maximal profile itself works. -/
theorem liLiu_some_S_iff_largest_diverges :
    ((∃ h, HypothesisS h) ↔ EvenTendstoInfinity largestLiLiuProfile) ∧
      (HypothesisS largestLiLiuProfile ↔ EvenTendstoInfinity largestLiLiuProfile) := by
  have self : HypothesisS largestLiLiuProfile ↔ EvenTendstoInfinity largestLiLiuProfile :=
    ⟨fun h => h.1.2.1,fun grow => (liLiu_hypothesisS_iff_largest _).2
      ⟨fun N _ _ => largestLiLiuProfile_pos N,grow,0,fun _ _ _ => le_rfl⟩⟩
  refine ⟨⟨?_,fun grow => ⟨_,self.2 grow⟩⟩,self⟩
  rintro ⟨h,hs⟩ B
  obtain ⟨K,test⟩ := (hs.1.2.1 B).and ((liLiu_hypothesisS_iff_largest h).1 hs).2.2
  exact ⟨K,fun N hn he => (test N hn he).1.trans (test N hn he).2⟩

end BandCollapse
