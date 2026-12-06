import CertificateModelBands
import CertificateComponents

/-! # Integrating the certified rectangles of one model shift -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory
namespace BandCollapse

def modelCut (d : SectionSevenData) (parts i : ℕ) : ℚ :=
  (d.lowerNodes.val 0 + (d.lowerNodes.val d.lowerNodes.lastIndex-d.lowerNodes.val 0)*i/parts)/d.modulus

def modelShiftCap (d : SectionSevenData) (parts k : ℕ) : ℕ → Option ℤ
  | 0 => some 0
  | j+1 => do
    let prev ← modelShiftCap d parts k j
    let a := modelCut d parts j
    let b := modelCut d parts (j+1)
    let v ← modelIntegrandBand d k a b
    return prev+⌈(b-a)*v.2*2^48⌉

noncomputable def SectionSevenData.modelShift (d : SectionSevenData) (k : ℕ) : ℝ :=
  Jfun (fun u => packedInterpolant d.lowerNodes d.lowerValues (d.modulus*u))
    (fun u => Real.sqrt u*packedInterpolant d.upperNodes d.upperValues u) k

/-- Every possible f and g value on a rectangle was included in the
model-integrand test. Summing widths times upper endpoints bounds J(k). -/
theorem modelShiftCap_sound {d : SectionSevenData} (hN : 0<d.modulus) (valid : d.admissible=true)
    {parts k : ℕ} (hp : 0<parts) {z : ℤ} (test : modelShiftCap d parts k parts=some z) :
    d.modelShift k ≤ (z:ℝ)/2^48 := by
  let f := fun u => packedInterpolant d.lowerNodes d.lowerValues (d.modulus*u)
  let g := fun u => Real.sqrt u*packedInterpolant d.upperNodes d.upperValues u
  let F := fun u : ℝ => f u*(g (u+k)-g (k-u))
  have adm := valid
  simp only [SectionSevenData.admissible,Bool.and_eq_true,decide_eq_true_eq] at adm
  have order := sampleVector_strictMono adm.1.1
  have NN : 0<(d.modulus:ℝ) := by exact_mod_cast hN
  have hspan := order.monotoneOn (by simp : 0 ∈ Set.Iic d.lowerNodes.lastIndex)
    (by simp [SampleVector.lastIndex]) (Nat.zero_le d.lowerNodes.lastIndex)
  have mono : Monotone (modelCut d parts) := by
    intro i j hij
    unfold modelCut
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d.modulus)
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg parts)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (sub_nonneg.mpr hspan)
  have cf (x v : SampleVector) : Continuous (packedInterpolant x v) :=
    let ⟨_,h⟩ := nodalWindow_lipschitz (fun i => (x.val i:ℝ)) (fun i => (v.val i:ℝ)) x.lastIndex
    h.continuous
  have hcont : Continuous F := by
    have hf : Continuous f := (cf _ _).comp (continuous_const.mul continuous_id)
    have hg : Continuous g := Real.continuous_sqrt.mul (cf _ _)
    exact hf.mul ((hg.comp (continuous_id.add continuous_const)).sub (hg.comp (continuous_const.sub continuous_id)))
  have part (n : ℕ) {s : ℤ} (h : modelShiftCap d parts k n=some s) :
      (∫ u in (modelCut d parts 0:ℝ)..(modelCut d parts n:ℝ), F u) ≤ (s:ℝ)/2^48 := by
    induction n generalizing s with
    | zero =>
      simp [modelShiftCap] at h
      subst s
      simp
    | succ n ih =>
      cases prev : modelShiftCap d parts k n with
      | none => simp [modelShiftCap,prev] at h
      | some v =>
        let a := modelCut d parts n
        let b := modelCut d parts (n+1)
        cases rect : modelIntegrandBand d k a b with
        | none => simp [modelShiftCap,prev,rect,a,b] at h
        | some r =>
          change modelIntegrandBand d k (modelCut d parts n) (modelCut d parts (n+1))=some r at rect
          simp [modelShiftCap,prev,rect] at h
          subst s
          have hab : (a:ℝ) ≤ b := Rat.cast_le.mpr (mono (Nat.le_succ _))
          have upper (y : ℝ) (hy : y ∈ Set.Icc (a:ℝ) b) : F y ≤ r.2 :=
            (modelIntegrandBand_sound valid rect hy).2
          have inch := intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable (μ:=volume) (a:ℝ) (b:ℝ))
            (intervalIntegrable_const (c:=(r.2:ℝ))) upper
          rw [intervalIntegral.integral_const] at inch
          have ceilQ := Int.le_ceil ((b-a)*r.2*(2:ℚ)^(48:ℕ))
          have bound := (Rat.cast_le (K:=ℝ)).mpr ceilQ
          push_cast at bound
          have top : ((b:ℝ)-(a:ℝ))*(r.2:ℝ) ≤ (⌈(b-a)*r.2*2^48⌉:ℝ)/2^48 :=
            (le_div_iff₀ (by norm_num)).mpr bound
          rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ (modelCut d parts n)) (hcont.intervalIntegrable _ _),
            Int.cast_add,add_div]
          exact add_le_add (ih prev) (inch.trans (by simpa only [smul_eq_mul] using top))
  have hs := part parts test
  let a := (d.lowerNodes.val 0:ℝ)/d.modulus
  let b := (d.lowerNodes.val d.lowerNodes.lastIndex:ℝ)/d.modulus
  have ab : a≤b := div_le_div_of_nonneg_right (Rat.cast_le.mpr hspan) NN.le
  have left : (modelCut d parts 0:ℝ)=a := by simp [modelCut,a]
  have right : (modelCut d parts parts:ℝ)=b := by
    simp [modelCut,b,mul_div_cancel_right₀ _ (show (parts:ℚ)≠0 by exact_mod_cast hp.ne')]
  rw [left,right,intervalIntegral.integral_of_le ab,← integral_Icc_eq_integral_Ioc] at hs
  unfold SectionSevenData.modelShift Jfun
  change (∫ u,F u) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Set.Icc a b) (μ:=volume) (f:=F) ?_]
  · exact hs
  · intro u hu
    have ofu : (d.modulus:ℝ)*u ∉ Set.Icc (d.lowerNodes.val 0:ℝ) (d.lowerNodes.val d.lowerNodes.lastIndex:ℝ) := by
      intro inside
      apply hu
      exact ⟨(div_le_iff₀ NN).mpr (mul_comm _ u ▸ inside.1),(le_div_iff₀ NN).mpr (mul_comm _ u ▸ inside.2)⟩
    have ff := nodalWindow_supported (x:=fun i => (d.lowerNodes.val i:ℝ))
      (v:=fun i => (d.lowerValues.val i:ℝ))
      (fun _ hi _ hj hij => Rat.cast_lt.mpr (order hi hj hij))
      (by exact_mod_cast adm.2.2.2.2.2.1) (by exact_mod_cast adm.2.2.2.2.2.2.1) _ ofu
    change f u*(g (u+k)-g (k-u))=0
    change f u=0 at ff
    rw [ff,zero_mul]

end BandCollapse
