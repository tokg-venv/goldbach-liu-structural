/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Operator
import GRHAvailable
import HalfPlane

/-! # The character domain of the P-block logarithmic derivative -/

set_option autoImplicit false
noncomputable section
open Filter DirichletCharacter
open scoped Topology
namespace BandCollapse

/-- Every odd complex Dirichlet character is nonprincipal, including at small moduli. -/
theorem oddCharacter_ne_one {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.Odd) :
    χ ≠ 1 := by
  rintro rfl
  change (1 : DirichletCharacter ℂ N) (-1) = -1 at hχ
  rw [MulChar.one_apply isUnit_neg_one] at hχ
  norm_num at hχ

/-- GRH gives holomorphy of the shifted L'/L for every nonprincipal character. -/
theorem differentiableOn_gchi_of_ne_one {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) : DifferentiableOn ℂ (gchi N χ) {w : ℂ | 0 < w.re} := by
  have hL := DirichletCharacter.differentiable_LFunction hχ
  intro w hw
  have hr : (1/2 : ℝ) < ((1/2 : ℂ)+w).re := by simpa using hw
  have hne := grh_dirichletL_nonvanishing N χ (1/2+w) hr (Or.inl hχ)
  exact (((hL.deriv.differentiableAt).div hL.differentiableAt hne).comp w
    (by fun_prop : DifferentiableAt ℂ (fun x : ℂ => 1/2+x) w)).differentiableWithinAt

/-- The logarithmic derivative of the principal character has residue −1 at 1.
The formula is independent of the assigned value of L at its pole. -/
theorem principal_logDeriv_residue (N : ℕ) [NeZero N] :
    Tendsto (fun z : ℂ => (z-1) * logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) z)
      (𝓝[≠] 1) (𝓝 (-1)) := by
  let F := DirichletCharacter.LFunctionTrivChar₁ N
  have hF := DirichletCharacter.differentiable_LFunctionTrivChar₁ N
  have hn : F 1 ≠ 0 := DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N
  have hc : ContinuousAt (fun z => (z-1) * (deriv F z/F z) - 1) 1 :=
    ((continuousAt_id.sub continuousAt_const).mul
      ((hF.deriv.continuous.continuousAt).div hF.continuous.continuousAt hn)).sub continuousAt_const
  have hlim : Tendsto (fun z => (z-1) * (deriv F z/F z) - 1) (𝓝[≠] 1) (𝓝 (-1)) := by
    simpa only [sub_self,zero_mul,zero_sub] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℂ)))
  apply hlim.congr'
  have hFn : ∀ᶠ z in 𝓝[≠] (1:ℂ), F z ≠ 0 :=
    (hF.continuous.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds
  filter_upwards [hFn,self_mem_nhdsWithin (a := (1:ℂ)) (s := ({1}ᶜ : Set ℂ))] with z hFz hz
  have hz' : z ≠ 1 := hz
  have hf : F z = (z-1) * (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) z) :=
    Function.update_of_ne hz' _ _
  have hLz := (mul_ne_zero_iff.mp (hf ▸ hFz)).2
  rw [show deriv F z = _ from DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one N hz', hf]
  rw [logDeriv_apply]
  change (z-1)*(((z-1)*deriv (LFunction (1 : DirichletCharacter ℂ N)) z+LFunction 1 z)/
    ((z-1)*LFunction 1 z))-1 = _
  field_simp [sub_ne_zero.mpr hz', hLz]
  ring

/-- The universal holomorphy premise in the older contour API is false for
every positive modulus: its principal character has a pole at shifted s=1/2. -/
theorem not_differentiableOn_gchi_principal (N : ℕ) [NeZero N] :
    ¬ DifferentiableOn ℂ (gchi N (1 : DirichletCharacter ℂ N)) {w : ℂ | 0 < w.re} := by
  intro H
  have hc := H.continuousOn.continuousAt (x := (1/2:ℂ))
    ((isOpen_re_gt 0).mem_nhds (by norm_num))
  have hc' : ContinuousAt (fun z : ℂ => gchi N 1 (z-1/2)) 1 := by
    have hc2 : ContinuousAt (gchi N 1) ((1:ℂ)-1/2) := by convert hc using 1; norm_num
    exact hc2.comp (f := fun z : ℂ => z-1/2) (by fun_prop)
  have h0 : ContinuousAt (fun z : ℂ => (z-1)*gchi N 1 (z-1/2)) 1 := (continuousAt_id.sub continuousAt_const).mul hc'
  have hlim : Tendsto (fun z : ℂ => (z-1)*logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) z)
      (𝓝[≠] 1) (𝓝 0) := by
    simpa only [gchi,show ∀ z : ℂ, 1/2+(z-1/2)=z by intro z; ring,sub_self,zero_mul] using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℂ)))
  have he := tendsto_nhds_unique hlim (principal_logDeriv_residue N)
  norm_num at he

end BandCollapse
