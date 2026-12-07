import CertificateModelPartition
import CertificateModelBounds

/-! # Signed rectangle enclosures for the complete Section 7 model sum -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

/-- The two coordinates enclose the same signed integral, with outward
rounding in units of 2^-48 at each rectangle. -/
def modelRectangleSum (d : SectionSevenData) (parts k : ℕ) : ℕ → Option (ℤ × ℤ)
  | 0 => some (0,0)
  | j+1 => do
    let prev ← modelRectangleSum d parts k j
    let a := modelCut d parts j
    let b := modelCut d parts (j+1)
    guard (a≤b)
    let r ← modelIntegrandBand d k a b
    return (prev.1+⌊(b-a)*r.1*2^48⌋,prev.2+⌈(b-a)*r.2*2^48⌉)

private theorem rectangle_portion {d : SectionSevenData} (adm : d.admissible=true)
    (k : ℕ) {a b : ℚ} (hab : a≤b) {r : ℚ × ℚ} (hr : modelIntegrandBand d k a b=some r) :
    modelShiftPortion d k a b ∈ Set.Icc ((⌊(b-a)*r.1*2^48⌋:ℝ)/2^48)
      ((⌈(b-a)*r.2*2^48⌉:ℝ)/2^48) := by
  let f := fun u : ℝ => packedInterpolant d.lowerNodes d.lowerValues (d.modulus*u)
  let g := fun u : ℝ => Real.sqrt u*packedInterpolant d.upperNodes d.upperValues u
  let F := fun u : ℝ => f u*(g (u+k)-g (k-u))
  have ab := (Rat.cast_le (K:=ℝ)).mpr hab
  have cf (x v : SampleVector) : Continuous (packedInterpolant x v) :=
    (nodalWindow_lipschitz (fun i => (x.val i:ℝ)) (fun i => (v.val i:ℝ)) x.lastIndex).choose_spec.continuous
  have cg : Continuous g := Real.continuous_sqrt.mul (cf _ _)
  have cont : Continuous F := ((cf _ _).comp (continuous_const.mul continuous_id)).mul
    ((cg.comp (continuous_id.add continuous_const)).sub (cg.comp (continuous_const.sub continuous_id)))
  have inc := cont.intervalIntegrable (μ:=volume) (a:ℝ) (b:ℝ)
  have left := intervalIntegral.integral_mono_on ab (intervalIntegrable_const (c:=(r.1:ℝ))) inc
    (fun x hx => (modelIntegrandBand_sound adm hr hx).1)
  have right := intervalIntegral.integral_mono_on ab inc (intervalIntegrable_const (c:=(r.2:ℝ)))
    (fun x hx => (modelIntegrandBand_sound adm hr hx).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at left right
  have l := (Rat.cast_le (K:=ℝ)).mpr (Int.floor_le ((b-a)*r.1*(2:ℚ)^(48:ℕ)))
  have u := (Rat.cast_le (K:=ℝ)).mpr (Int.le_ceil ((b-a)*r.2*(2:ℚ)^(48:ℕ)))
  push_cast at l u
  exact ⟨((div_le_iff₀ (by norm_num)).mpr l).trans left,
    right.trans ((le_div_iff₀ (by norm_num)).mpr u)⟩

private theorem rectangle_prefix {d : SectionSevenData} (adm : d.admissible=true)
    (parts k j : ℕ) {z : ℤ × ℤ} (check : modelRectangleSum d parts k j=some z) :
    modelShiftPortion d k (modelCut d parts 0) (modelCut d parts j) ∈
      Set.Icc ((z.1:ℝ)/2^48) ((z.2:ℝ)/2^48) := by
  induction j generalizing z with
  | zero =>
    simp [modelRectangleSum] at check
    subst z
    simp [modelShiftPortion]
  | succ j ih =>
    let a := modelCut d parts j
    let b := modelCut d parts (j+1)
    cases prev : modelRectangleSum d parts k j with
    | none => simp [modelRectangleSum,prev] at check
    | some v =>
      by_cases ab : a≤b
      · cases hr : modelIntegrandBand d k a b with
        | none => simp [modelRectangleSum,prev,ab,hr,a,b] at check
        | some r =>
          change modelIntegrandBand d k (modelCut d parts j) (modelCut d parts (j+1))=some r at hr
          have ab' : modelCut d parts j ≤ modelCut d parts (j+1) := ab
          simp [modelRectangleSum,prev,ab',hr] at check
          subst z
          rw [← modelShiftPortion_add d k _ (modelCut d parts j),Int.cast_add,Int.cast_add,add_div,add_div]
          have cell := rectangle_portion adm k ab' hr
          exact ⟨add_le_add (ih prev).1 cell.1,add_le_add (ih prev).2 cell.2⟩
      · have ab' : ¬ modelCut d parts j ≤ modelCut d parts (j+1) := ab
        simp [modelRectangleSum,prev,ab'] at check

private theorem rectangle_shift {d : SectionSevenData} (hn : 0<d.modulus) (adm : d.admissible=true)
    {parts k : ℕ} (hp : 0<parts) {z : ℤ × ℤ} (check : modelRectangleSum d parts k parts=some z) :
    d.modelShift k ∈ Set.Icc ((z.1:ℝ)/2^48) ((z.2:ℝ)/2^48) := by
  have h := rectangle_prefix adm parts k parts check
  rw [modelShift_eq_full_portion hn adm]
  simpa [modelCut,mul_div_cancel_right₀ _ (show (parts:ℚ)≠0 by exact_mod_cast hp.ne')] using h

private theorem factor_eq (n : ℕ) : singularSeries n = 2*twinPrimeConstant*(modelFactor n:ℝ) := by
  simp only [singularSeries,modelFactor,Rat.cast_prod,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast,
    Rat.cast_one,Rat.cast_ofNat]

/-- Exact finite factorization with the same shift limit as the packed quotient. -/
theorem packed_model_eq_sum {d : SectionSevenData} {K : ℕ} (lim : (windowShiftLimits d).2.2=K) :
    d.model = 2*twinPrimeConstant *
      ∑ j ∈ Finset.range K, (modelFactor ((1+j)*d.modulus):ℝ)*d.modelShift (1+j) := by
  have ceil_cast (q : ℚ) : ⌈(q:ℝ)⌉₊=⌈q⌉₊ :=
    Nat.ceil_congr fun n => by exact_mod_cast (Iff.rfl : q≤(n:ℚ) ↔ _)
  have kr : ⌈(d.lowerNodes.val d.lowerNodes.lastIndex:ℝ)/d.modulus+
        (d.upperNodes.val d.upperNodes.lastIndex:ℝ)⌉₊-1=K := by
    rw [← lim]
    unfold windowShiftLimits
    dsimp only
    rw [← ceil_cast]
    push_cast
    rfl
  unfold SectionSevenData.model modelSum
  dsimp only
  rw [kr]
  simp_rw [factor_eq, mul_assoc (2*twinPrimeConstant)]
  rw [← Finset.mul_sum]
  congr 1
  change (∑ j ∈ Finset.Icc 1 K, (modelFactor (j*d.modulus):ℝ)*d.modelShift j) = _
  clear lim kr
  induction K with
  | zero => simp
  | succ t ih => rw [Finset.sum_Icc_succ_top (by omega : 1≤t+1),Finset.sum_range_succ,ih,Nat.add_comm 1 t]

def ModelSumEnvelope (d : SectionSevenData) (start count : ℕ) (lo hi : ℤ) : Prop :=
  (∑ j ∈ Finset.range count, (modelFactor ((start+j)*d.modulus):ℝ)*d.modelShift (start+j)) ∈
    Set.Icc ((lo:ℝ)/2^48) ((hi:ℝ)/2^48)

/-- Multiply both signed endpoints by the nonnegative rational Euler factor. -/
def modelRectangleFactor (d : SectionSevenData) (parts k : ℕ) : Option (ℤ × ℤ) := do
  let r ← modelRectangleSum d parts k parts
  let q := modelFactor (k*d.modulus)
  return (⌊q*(r.1:ℚ)⌋,⌈q*(r.2:ℚ)⌉)

theorem checked_model_rectangle {d : SectionSevenData} (hn : 0<d.modulus) (adm : d.admissible=true)
    (parts k : ℕ) (hp : 0<parts) (lo hi : ℤ) (check : (modelRectangleFactor d parts k).any (fun z => z.1 == lo && z.2 == hi) = true) :
    ModelSumEnvelope d k 1 lo hi := by
  cases e : modelRectangleSum d parts k parts with
  | none => simp [modelRectangleFactor,e] at check
  | some z =>
    simp [modelRectangleFactor,e] at check
    obtain ⟨rfl,rfl⟩ := check
    let q := modelFactor (k*d.modulus)
    have pos : 0 ≤ (q:ℝ) := by
      have h := (singularSeries_pos' (N:=k*d.modulus)).le
      rw [factor_eq] at h
      exact nonneg_of_mul_nonneg_right h (by linarith [twin_constant_certificate.1])
    have h := rectangle_shift hn adm hp e
    have l := (Rat.cast_le (K:=ℝ)).mpr (Int.floor_le (q*(z.1:ℚ)))
    have u := (Rat.cast_le (K:=ℝ)).mpr (Int.le_ceil (q*(z.2:ℚ)))
    push_cast at l u
    simp only [ModelSumEnvelope,Finset.sum_range_one,Nat.add_zero]
    exact ⟨(div_le_div_of_nonneg_right l (by positivity)).trans (by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h.1 pos),
      (mul_le_mul_of_nonneg_left h.2 pos).trans (by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right u (by positivity))⟩

theorem model_envelope_append {d : SectionSevenData} {k a b : ℕ} {l r L R : ℤ}
    (left : ModelSumEnvelope d k a l r) (right : ModelSumEnvelope d (k+a) b L R) :
    ModelSumEnvelope d k (a+b) (l+L) (r+R) := by
  unfold ModelSumEnvelope at *
  rw [Finset.sum_range_add,Int.cast_add,Int.cast_add,add_div,add_div]
  simp only [← Nat.add_assoc]
  exact ⟨add_le_add left.1 right.1,add_le_add left.2 right.2⟩

theorem packed_model_of_envelope {d : SectionSevenData} {K : ℕ} (lim : (windowShiftLimits d).2.2=K)
    {lo hi : ℤ} (h : ModelSumEnvelope d 1 K lo hi) :
    d.model ∈ Set.Icc (2*twinPrimeConstant*((lo:ℝ)/2^48)) (2*twinPrimeConstant*((hi:ℝ)/2^48)) := by
  rw [packed_model_eq_sum lim]
  have hp : 0 ≤ 2*twinPrimeConstant := by linarith [twin_constant_certificate.1]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hp,mul_le_mul_of_nonneg_left h.2 hp⟩


/-- A lower bound on each energy controls the upper endpoint of the
quotient. The two signed component intervals determine the absolute value. -/
theorem packed_quotient_upper {d : SectionSevenData} (hn : 0<d.modulus) (adm : d.admissible=true)
    {α β al ah ml mh e g r q : ℝ}
    (ha : d.arithmetic ∈ Set.Icc al ah) (hm : d.model ∈ Set.Icc ml mh)
    (he : e≤d.lowerEnergy α β) (hg : g≤d.upperEnergy α β)
    (ep : 0≤e) (gp : 0≤g) (rp : 0<r) (qp : 0≤q)
    (root : r^2≤e*g) (upper : ah-ml≤q*r) (lower : mh-al≤q*r) :
    d.quotient α β ≤ q := by
  rw [packed_quotient_eq_components d hn adm]
  have hprod := mul_le_mul he hg gp (ep.trans he)
  have hr : r ≤ Real.sqrt (d.lowerEnergy α β*d.upperEnergy α β) :=
    (Real.le_sqrt rp.le (mul_nonneg (ep.trans he) (gp.trans hg))).mpr (root.trans hprod)
  apply (div_le_iff₀ (rp.trans_le hr)).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left hr qp)
  exact abs_le.mpr ⟨by linarith only [lower,hm.2,ha.1],(sub_le_sub ha.2 hm.1).trans upper⟩

open Lean Elab Command
declare_syntax_cat modelRectEntry
syntax "(" windowInt "," windowInt ")" : modelRectEntry

/-- Each row is independently recomputed against the original samples in
the kernel. Successive shifts cover a consecutive range beginning at one. -/
elab "check_model_envelopes " result:ident " on " data:ident " with " adm:ident
    " parts " parts:num " bounds " "[" entries:modelRectEntry,* "]" : command => do
  let num := fun (n : Nat) => Syntax.mkNumLit (toString n)
  let readInt := fun (s : TSyntax `windowInt) => do
    match s with
    | `(windowInt| - $n:num) => pure (-(n.getNat:Int))
    | `(windowInt| $n:num) => pure (n.getNat:Int)
    | _ => throwError "expected a signed rectangle bound"
  let lit := fun (z : Int) => do
    if z<0 then `(- $(num z.natAbs):num) else `($(num z.natAbs):num)
  let mut previous : TSyntax `term ← `(show ModelSumEnvelope $data 1 0 0 0 from by simp [ModelSumEnvelope])
  let mut count := 0
  let mut lo : Int := 0
  let mut hi : Int := 0
  for e in entries.getElems do
    let `(modelRectEntry| ($l:windowInt,$u:windowInt)) := e | throwError "expected a rectangle pair"
    let lz ← readInt l
    let uz ← readInt u
    count := count+1
    let name := mkIdent (result.getId.appendAfter ("_to"++toString count))
    let piece ← `(checked_model_rectangle (by decide) $adm $parts $(num count) (by decide)
      $(← lit lz) $(← lit uz) (by decide +kernel))
    elabCommand (← `(private theorem $name : ModelSumEnvelope $data 1 $(num count) $(← lit (lo+lz)) $(← lit (hi+uz)) :=
      model_envelope_append (a:=$(num (count-1))) (b:=1) (l:=$(← lit lo)) (r:=$(← lit hi))
        (L:=$(← lit lz)) (R:=$(← lit uz)) $previous $piece))
    previous := name
    lo := lo+lz
    hi := hi+uz
  elabCommand (← `(theorem $result : ModelSumEnvelope $data 1 $(num count) $(← lit lo) $(← lit hi) := $previous))

end BandCollapse
