import CertificateMeshRanges
import CertificateWindowArithmetic

/-! # Signed enclosures for a model integrand on a complete physical subinterval -/
set_option autoImplicit false
namespace BandCollapse

def bandProduct (a b : ℚ × ℚ) : ℚ × ℚ :=
  (min (min (a.1*b.1) (a.1*b.2)) (min (a.2*b.1) (a.2*b.2)),
   max (max (a.1*b.1) (a.1*b.2)) (max (a.2*b.1) (a.2*b.2)))

private theorem scaled_between {l r y : ℝ} (h : y ∈ Set.Icc l r) (c : ℝ) :
    c*y ∈ Set.Icc (min (c*l) (c*r)) (max (c*l) (c*r)) := by
  rcases le_total 0 c with hc|hc
  · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_left h.1 hc),
      (mul_le_mul_of_nonneg_left h.2 hc).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_left h.2 hc),
      (mul_le_mul_of_nonpos_left h.1 hc).trans (le_max_left ..)⟩

theorem bandProduct_sound {a b : ℚ × ℚ} {x y : ℝ} (hx : x ∈ Set.Icc (a.1:ℝ) (a.2:ℝ))
    (hy : y ∈ Set.Icc (b.1:ℝ) (b.2:ℝ)) :
    x*y ∈ Set.Icc ((bandProduct a b).1:ℝ) ((bandProduct a b).2:ℝ) := by
  unfold bandProduct
  push_cast
  have low := scaled_between hy (a.1:ℝ)
  have high := scaled_between hy (a.2:ℝ)
  rcases le_total 0 y with hp|hn
  · exact ⟨(min_le_left ..).trans (low.1.trans (mul_le_mul_of_nonneg_right hx.1 hp)),
      ((mul_le_mul_of_nonneg_right hx.2 hp).trans high.2).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (high.1.trans (mul_le_mul_of_nonpos_right hx.2 hn)),
      ((mul_le_mul_of_nonpos_right hx.1 hn).trans low.2).trans (le_max_left ..)⟩

def windowRootFloor (a : ℚ) : ℕ := Nat.sqrt (a.num.toNat * (2^32)^2/a.den)

def sqrtWindowBand (a b : ℚ) : ℚ × ℚ := ((windowRootFloor a:ℚ)/2^32,((windowRootFloor b:ℚ)+1)/2^32)

private theorem windowRoot_spec {a : ℚ} (ha : 0≤a) :
    Real.sqrt (a:ℝ) ∈ Set.Icc ((windowRootFloor a:ℝ)/2^32) (((windowRootFloor a:ℝ)+1)/2^32) := by
  have h := scaled_sqrt_ratio a.num.toNat a.den (2^32) a.den_pos (by decide)
  have he : (a.num.toNat:ℝ)/(a.den:ℝ)=(a:ℝ) := by
    have hi : (a.num.toNat:ℝ)=(a.num:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr ha))
    rw [hi]
    exact (Rat.cast_def _).symm
  rw [he] at h
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,windowRootFloor] using h

theorem sqrtWindowBand_sound {a b : ℚ} (ha : 0≤a) {x : ℝ} (hx : x ∈ Set.Icc (a:ℝ) (b:ℝ)) :
    Real.sqrt x ∈ Set.Icc ((sqrtWindowBand a b).1:ℝ) ((sqrtWindowBand a b).2:ℝ) := by
  have hb := ha.trans (Rat.cast_le.mp (hx.1.trans hx.2))
  unfold sqrtWindowBand
  push_cast
  exact ⟨(windowRoot_spec ha).1.trans (Real.sqrt_le_sqrt hx.1),
    (Real.sqrt_le_sqrt hx.2).trans (windowRoot_spec hb).2⟩

def modelIntegrandBand (d : SectionSevenData) (k : ℕ) (a b : ℚ) : Option (ℚ × ℚ) := do
  guard (0≤(k:ℚ)+a ∧ 0≤(k:ℚ)-b)
  let f ← windowRange d.lowerNodes d.lowerValues (d.modulus*a) (d.modulus*b)
  let p ← windowRange d.upperNodes d.upperValues (k+a) (k+b)
  let n ← windowRange d.upperNodes d.upperValues (k-b) (k-a)
  let plus := bandProduct (sqrtWindowBand (k+a) (k+b)) p
  let minus := bandProduct (sqrtWindowBand (k-b) (k-a)) n
  return bandProduct f (plus.1-minus.2,plus.2-minus.1)

theorem modelIntegrandBand_sound {d : SectionSevenData} (valid : d.admissible=true) {k : ℕ} {a b : ℚ}
    {band : ℚ × ℚ} (check : modelIntegrandBand d k a b=some band) {u : ℝ}
    (hu : u ∈ Set.Icc (a:ℝ) (b:ℝ)) :
    let f := fun y => packedInterpolant d.lowerNodes d.lowerValues (d.modulus*y)
    let g := fun y => Real.sqrt y*packedInterpolant d.upperNodes d.upperValues y
    f u*(g (u+k)-g (k-u)) ∈ Set.Icc (band.1:ℝ) (band.2:ℝ) := by
  simp only [SectionSevenData.admissible,Bool.and_eq_true,decide_eq_true_eq] at valid
  have hL := sampleVector_strictMono valid.1.1
  have hU := sampleVector_strictMono valid.1.2
  by_cases h0 : 0≤(k:ℚ)+a ∧ 0≤(k:ℚ)-b
  · cases hf : windowRange d.lowerNodes d.lowerValues (d.modulus*a) (d.modulus*b) with
    | none => simp [modelIntegrandBand,h0,hf] at check
    | some f =>
      cases hp : windowRange d.upperNodes d.upperValues (k+a) (k+b) with
      | none => simp [modelIntegrandBand,h0,hf,hp] at check
      | some p =>
        cases hn : windowRange d.upperNodes d.upperValues (k-b) (k-a) with
        | none => simp [modelIntegrandBand,h0,hf,hp,hn] at check
        | some n =>
          simp [modelIntegrandBand,h0,hf,hp,hn] at check
          subst band
          have lf : (d.modulus:ℝ)*u ∈ Set.Icc ((d.modulus*a:ℚ):ℝ) ((d.modulus*b:ℚ):ℝ) := by
            push_cast
            exact ⟨mul_le_mul_of_nonneg_left hu.1 (Nat.cast_nonneg _),mul_le_mul_of_nonneg_left hu.2 (Nat.cast_nonneg _)⟩
          have pl : u+k ∈ Set.Icc ((k+a:ℚ):ℝ) ((k+b:ℚ):ℝ) := by push_cast; constructor <;> linarith [hu.1,hu.2]
          have ne : k-u ∈ Set.Icc ((k-b:ℚ):ℝ) ((k-a:ℚ):ℝ) := by push_cast; constructor <;> linarith [hu.1,hu.2]
          have plus := bandProduct_sound (sqrtWindowBand_sound h0.1 pl) (windowRange_sound _ _ hU hp pl)
          have minus := bandProduct_sound (sqrtWindowBand_sound h0.2 ne) (windowRange_sound _ _ hU hn ne)
          apply bandProduct_sound (windowRange_sound _ _ hL hf lf)
          push_cast
          exact ⟨sub_le_sub plus.1 minus.2,sub_le_sub plus.2 minus.1⟩
  · have h' : ¬(0≤(k:ℚ)+a ∧ b≤k) := by simpa only [sub_nonneg] using h0
    simp [modelIntegrandBand,h'] at check

end BandCollapse
