import Lemma34ZeroHeights
import ConditionalGoldbach.Proofs.PoleLogDerivative
import Mathlib.Order.SuccPred.LinearLocallyFinite
import Mathlib.Order.Prod.Lex.Basic

/-! # An integer enumeration of the primitive zeros with their true multiplicities -/

set_option autoImplicit false
noncomputable section
open ConditionalGoldbach Complex Metric Set Filter
namespace BandCollapse

private theorem ordered_zero_equiv {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (hχ : χ.Odd) (hp : χ.IsPrimitive) :
    ∃ e : ℤ ≃ ZeroIndex χ, Monotone (fun n => (e n).val.1.im) ∧
      Tendsto (fun n => (e n).val.1.im) atBot atBot ∧ Tendsto (fun n => (e n).val.1.im) atTop atTop := by
  classical
  let key (p : ZeroIndex χ) : ℝ ×ₗ ℕ := toLex (p.val.1.im,p.val.2)
  have hre (p : ZeroIndex χ) : p.val.1.re=1/2 := grh_dirichletL_zeros d χ _ p.property.1
    p.property.2.1 p.property.2.2.1
  have inj : Function.Injective key := by
    intro p q eq
    have hi := congrArg (fun z : ℝ ×ₗ ℕ => (ofLex z).1) eq
    have hj := congrArg (fun z : ℝ ×ₗ ℕ => (ofLex z).2) eq
    exact Subtype.ext (Prod.ext (Complex.ext ((hre p).trans (hre q).symm) hi) hj)
  let _ : LinearOrder (ZeroIndex χ) := LinearOrder.lift' key inj
  have heightMono : Monotone (fun p : ZeroIndex χ => p.val.1.im) :=
    fun {p q} h => Prod.Lex.monotone_fst (key p) (key q) h
  have lt_of_height {p q : ZeroIndex χ} (h : p.val.1.im < q.val.1.im) : p < q :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
  let _ : Nonempty (ZeroIndex χ) := ⟨(primitive_zero_heights_unbounded hχ hp 0).1.choose⟩
  let _ : NoMaxOrder (ZeroIndex χ) := ⟨fun p => by
    obtain ⟨q,h⟩ := (primitive_zero_heights_unbounded hχ hp p.val.1.im).1
    exact ⟨q,lt_of_height h⟩⟩
  let _ : NoMinOrder (ZeroIndex χ) := ⟨fun p => by
    obtain ⟨q,h⟩ := (primitive_zero_heights_unbounded hχ hp p.val.1.im).2
    exact ⟨q,lt_of_height h⟩⟩
  let _ : LocallyFiniteOrder (ZeroIndex χ) := LocallyFiniteOrder.ofFiniteIcc fun p q => by
    let R := 1+|p.val.1.im|+|q.val.1.im|
    apply (zeroIndex_preimage_compact_finite χ (odd_character_ne_one χ hχ)
      (isCompact_closedBall (0:ℂ) R)).subset
    intro x hx
    apply mem_closedBall_zero_iff.mpr
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have hlo := heightMono hx.1
    have hhi := heightMono hx.2
    have hi : |x.val.1.im| ≤ |p.val.1.im|+|q.val.1.im| := abs_le.mpr
      ⟨by linarith [neg_abs_le p.val.1.im,abs_nonneg q.val.1.im],
        by linarith [le_abs_self q.val.1.im,abs_nonneg p.val.1.im]⟩
    rw [hre]
    dsimp only [R]
    norm_num at *
    linarith
  let _ := LinearLocallyFiniteOrder.succOrder (ZeroIndex χ)
  let _ := LinearLocallyFiniteOrder.predOrder (ZeroIndex χ)
  let e : ℤ ≃o ZeroIndex χ := orderIsoIntOfLinearSuccPredArch.symm
  have hm := heightMono.comp e.monotone
  refine ⟨e.toEquiv,hm,tendsto_atBot_atBot_of_monotone hm ?_,tendsto_atTop_atTop_of_monotone hm ?_⟩
  · intro t
    obtain ⟨p,h⟩ := (primitive_zero_heights_unbounded hχ hp t).2
    exact ⟨e.symm p,by simpa using h.le⟩
  · intro t
    obtain ⟨p,h⟩ := (primitive_zero_heights_unbounded hχ hp t).1
    exact ⟨e.symm p,by simpa using h.le⟩

/-- The integer enumeration promised in (3.5), with a bijection to the actual
multiplicity-labelled zeros and both analytic fields of the paper's original interface. -/
theorem exists_zeroEnumeration_lemma33Data {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.Odd) :
    ∃ Z : ZeroEnumeration χ, Lemma33Data χ Z ∧ ∃ e : ℤ ≃ ZeroIndex χ.primitiveCharacter,
      ∀ n : ℤ, (e n).val.1.im = Z.γ n := by
  classical
  have hodd := primitiveCharacter_odd χ hχ
  obtain ⟨e,hm,hbot,htop⟩ := ordered_zero_equiv hodd χ.primitiveCharacter_isPrimitive
  have point (p : ZeroIndex χ.primitiveCharacter) : p.val.1 = 1/2+(p.val.1.im:ℂ)*I := by
    have hre := grh_dirichletL_zeros _ χ.primitiveCharacter _ p.property.1 p.property.2.1 p.property.2.2.1
    apply Complex.ext <;> simp [hre]
  let Z : ZeroEnumeration χ := {
    γ := fun n => (e n).val.1.im
    monotone := hm
    tendsto_atBot := hbot
    tendsto_atTop := htop
    zero_mem := fun n => point (e n) ▸ (e n).property.2.2.1
    zero_complete := fun z h₁ h₂ hz => by
      let p : ZeroIndex χ.primitiveCharacter := ⟨(z,0), h₁,h₂,hz,
        LFunction_orderNat_pos_of_zero _ (odd_character_ne_one χ.primitiveCharacter hodd) hz⟩
      exact ⟨e.symm p,by simpa using point p⟩
    strip_card_bound := by
      obtain ⟨C,hC,cap⟩ := canonical_zero_strip_count
      refine ⟨C,hC.le,fun t => ?_⟩
      obtain ⟨hs,hbound⟩ := cap N χ hχ t
      let s := e ⁻¹' zeroWindow χ.primitiveCharacter t
      have small : s.Finite := hs.preimage e.injective.injOn
      refine ⟨small.toFinset,fun n => small.mem_toFinset,?_⟩
      have hcard : s.ncard = (zeroWindow χ.primitiveCharacter t).ncard :=
        Set.ncard_preimage_of_injective_subset_range e.injective (by simp)
      rwa [← Set.ncard_eq_toFinset_card s small, hcard] }
  exact ⟨Z,lemma33Data_of_zeroIndex_equiv hχ Z e (fun _ => rfl),e,fun _ => rfl⟩

/-- The original three Lemma 3.4 formulas for one common two-sided integer
enumeration. Oddness and the half-plane/strip restrictions are the full set
of character and domain hypotheses. -/
theorem lemma34_integer_form {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.Odd) :
    ∃ Z : ZeroEnumeration χ,
      (∀ s : ℂ, 0<s.re → logDeriv (completedPrimitiveL χ) (1/2+s) - logDeriv (completedPrimitiveL χ) 2 = Zchi Z.γ s) ∧
      (∀ s : ℂ, 0<s.re → gchi N χ s = Zchi Z.γ s + logDeriv χ.LFunction 2 -
        (1/2)*(GammaLogDeriv (3/4+s/2)-GammaLogDeriv (3/2)) + echi χ (1/2+s) - echi χ 2) ∧
      (∀ a b : ℝ, 0<a → a≤b → ∃ C : ℝ, 0<C ∧ ∀ σ∈Icc a b, ∀ t : ℝ,
        ‖gchi N χ ((σ:ℂ)+(t:ℂ)*I)‖ ≤ C*Real.log ((N:ℝ)*(|t|+2))*(1+Real.log (|t|+2))) := by
  obtain ⟨Z,H,_⟩ := exists_zeroEnumeration_lemma33Data hχ
  refine ⟨Z,fun _ hs => Zchi_eq_logDeriv H hs,fun _ hs => gchi_eq_lemma34 H hχ
    (fun _ hu => logDeriv_eq_primitive_add_echi hχ hu) hs,fun a b ha hab => ?_⟩
  obtain ⟨C,hC,h⟩ := gchi_growth_on_strip ha hab
  exact ⟨C,hC,h N χ (odd_character_ne_one χ hχ)⟩

end BandCollapse
