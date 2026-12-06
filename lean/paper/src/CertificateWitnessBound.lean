import CertificateMeshOrder
import EnergyMatrixBound

/-! # Testing the Hardy residual operator on packed Section 7 data -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

def SampleVector.lastIndex (v : SampleVector) := v.data.count-1

/-- Finitely many exact checks suffice to establish both ordered positive
supports, their separation, and the vanishing boundary values. -/
def SectionSevenData.admissible (d : SectionSevenData) : Bool :=
  let x := d.lowerNodes
  let y := d.upperNodes
  x.data.ordered x.bits && y.data.ordered y.bits &&
    decide (x.data.count = d.lowerValues.data.count ∧ y.data.count = d.upperValues.data.count ∧
      0 < x.val 0 ∧ x.val x.lastIndex / d.modulus < y.val 0 ∧
      d.lowerValues.val 0=0 ∧ d.lowerValues.val x.lastIndex=0 ∧
      d.upperValues.val 0=0 ∧ d.upperValues.val y.lastIndex=0)

/-- The actual physical-grid interpolant determined by a packed pair of
coordinate and value arrays. -/
def packedInterpolant (x v : SampleVector) : ℝ → ℝ :=
  nodalWindow (fun i => (x.val i:ℝ)) (fun i => (v.val i:ℝ)) x.lastIndex

def sectionSevenQuotient (N : ℕ) (α β af bf ag bg : ℝ) (f χ : ℝ → ℝ) : ℝ :=
  let g := fun u => Real.sqrt u*χ u
  let K := ⌈bf+bg⌉₊-1
  let A := lambdaSum N ⌊bf*N⌋₊ (⌈bg-af⌉₊-1) K f g
  let M := modelSum N K (fun k => Jfun f g k)
  let Ef := ∫ u, rieszIntervalWeight N α β af u * (deriv (fun x => f x / Real.sqrt x) u)^2
  let Eg := ∫ u, rieszIntervalWeight N α β ag u * (deriv χ u)^2
  2*Real.pi*|A-M|/(Real.sqrt Eg*Real.sqrt Ef)

/-- Exactly the archived representation: the lower window is physical
on the m=Nu grid; the upper table records g(u)/sqrt(u). -/
def SectionSevenData.quotient (d : SectionSevenData) (α β : ℝ) : ℝ :=
  let x := d.lowerNodes
  let y := d.upperNodes
  sectionSevenQuotient d.modulus α β ((x.val 0:ℝ)/d.modulus) ((x.val x.lastIndex:ℝ)/d.modulus)
    (y.val 0) (y.val y.lastIndex) (fun u => packedInterpolant x d.lowerValues (d.modulus*u))
    (packedInterpolant y d.upperValues)

theorem packed_window_quotient_le (d : SectionSevenData) [NeZero d.modulus] {α β : ℝ}
    (hN : 2<d.modulus) (hα : 0<α) (hab : α<β) (hb : β<1/2)
    (valid : d.admissible = true) :
    d.quotient α β ≤ ‖hardyResidualOperator d.modulus hα (hα.trans hab) (hab.trans hb) hb‖ := by
  let x := d.lowerNodes
  let y := d.upperNodes
  simp only [SectionSevenData.admissible,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨hx,hy⟩,_,_,hx0,hsep,hf0,hfn,hg0,hgn⟩ := valid
  have hN0 : (0:ℝ)<d.modulus := by exact_mod_cast (show 0<d.modulus by omega)
  have hxx : StrictMonoOn (fun i => (x.val i:ℝ)) (Set.Iic x.lastIndex) :=
    fun _ hi _ hj h => Rat.cast_lt.mpr (sampleVector_strictMono hx hi hj h)
  have hyy : StrictMonoOn (fun i => (y.val i:ℝ)) (Set.Iic y.lastIndex) :=
    fun _ hi _ hj h => Rat.cast_lt.mpr (sampleVector_strictMono hy hi hj h)
  have hxspan : (x.val 0:ℝ) ≤ (x.val x.lastIndex:ℝ) := hxx.monotoneOn (by simp) (by simp) (Nat.zero_le _)
  have hyspan : (y.val 0:ℝ) ≤ (y.val y.lastIndex:ℝ) := hyy.monotoneOn (by simp) (by simp) (Nat.zero_le _)
  obtain ⟨Lf,hf⟩ := nodalWindow_lipschitz (fun i => (x.val i:ℝ)) (fun i => (d.lowerValues.val i:ℝ)) x.lastIndex
  obtain ⟨Lg,hg⟩ := nodalWindow_lipschitz (fun i => (y.val i:ℝ)) (fun i => (d.upperValues.val i:ℝ)) y.lastIndex
  have hscale : LipschitzWith ‖(d.modulus:ℝ)‖₊ (fun u : ℝ => d.modulus*u) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v; simp [Real.dist_eq,← mul_sub,abs_mul]
  have hsf (u : ℝ) (hu : u ∉ Set.Icc ((x.val 0:ℝ)/d.modulus) ((x.val x.lastIndex:ℝ)/d.modulus)) :
      packedInterpolant x d.lowerValues (d.modulus*u)=0 := by
    apply nodalWindow_supported hxx (by exact_mod_cast hf0) (by exact_mod_cast hfn)
    exact fun hh => hu ⟨(div_le_iff₀ hN0).mpr (mul_comm (d.modulus:ℝ) u ▸ hh.1),
      (le_div_iff₀ hN0).mpr (mul_comm (d.modulus:ℝ) u ▸ hh.2)⟩
  have hsg := nodalWindow_supported hyy (v := fun i => (d.upperValues.val i:ℝ))
    (by exact_mod_cast hg0) (by exact_mod_cast hgn)
  have h := hardy_interpolated_window_matrix_bound hN hα (hα.trans hab) (hab.trans hb) hb hab
    (div_pos (by exact_mod_cast hx0) hN0) (div_le_div_of_nonneg_right hxspan hN0.le)
    (by exact_mod_cast hsep) hyspan (hf.comp hscale) hg hsf hsg
  dsimp only at h
  unfold SectionSevenData.quotient sectionSevenQuotient
  dsimp only
  apply div_le_of_le_mul₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg (hardyResidualOperator d.modulus hα (hα.trans hab) (hab.trans hb) hb))
  simpa only [mul_assoc,Function.comp_def,packedInterpolant] using h

/-- The paper's residual norm at the two specified vertical lines. -/
def sectionSevenOperatorNorm (N : ℕ) [NeZero N] (hlog : 8 < Real.log (N:ℝ)) : ℝ :=
  let hα : 0 < 1/Real.log (N:ℝ) := one_div_pos.mpr (by linarith)
  let hab : 1/Real.log (N:ℝ) < 1/8 := by
    apply (one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<8) hlog)
  ‖hardyResidualOperator N hα (by norm_num : (0:ℝ)<1/8) (hab.trans (by norm_num)) (by norm_num)‖

theorem packed_window_paper_quotient_le (d : SectionSevenData) {N : ℕ} [NeZero N] (he : d.modulus=N)
    (hN : 2<N) (hlog : 8 < Real.log (N:ℝ)) (valid : d.admissible=true) :
    d.quotient (1/Real.log (N:ℝ)) (1/8) ≤ sectionSevenOperatorNorm N hlog := by
  subst N
  apply packed_window_quotient_le d hN (one_div_pos.mpr (by linarith))
    (one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<8) hlog) (by norm_num) valid

end BandCollapse
