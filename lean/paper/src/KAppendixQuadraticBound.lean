/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KAppendixHilbertSchmidt

/-! # An L² bound for the original two-line K quadratic form -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

private def squareMean {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) : ℝ :=
  Real.sqrt (∫ x, ‖f x‖^2 ∂μ)

private def kernelSlot (k : ℝ × ℝ → ℂ) (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  starRingEnd ℂ (∫ y, k (x,y) * g y) * f x

private theorem kernelSlot_bound {k : ℝ × ℝ → ℂ} {f g : ℝ → ℂ}
    (hk : MemLp k 2 ((volume : Measure ℝ).prod volume)) (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (kernelSlot k f g) ∧
    ‖∫ x, kernelSlot k f g x‖ ≤ squareMean (volume.prod volume) k *
      squareMean volume f * squareMean volume g := by
  let G := fun p : ℝ × ℝ => f p.1 * (starRingEnd ℂ) (g p.2)
  have hg' : MemLp (fun y => starRingEnd ℂ (g y)) 2 := by
    apply hg.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    exact ae_of_all _ (fun _ => (RCLike.norm_conj _).symm)
  have hG : MemLp G 2 (volume.prod volume) := memLp_two_mul_prod hf hg'
  have hk' : MemLp (fun p => starRingEnd ℂ (k p)) 2 (volume.prod volume) := by
    apply hk.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hk.aestronglyMeasurable)
    exact ae_of_all _ (fun _ => (RCLike.norm_conj _).symm)
  let J := fun p : ℝ × ℝ => starRingEnd ℂ (k p) * G p
  have hJ : Integrable J (volume.prod volume) := hk'.integrable_mul hG
  have hslot (x : ℝ) : (∫ y, J (x,y)) = kernelSlot k f g x := by
    have he (y : ℝ) : J (x,y) = starRingEnd ℂ (k (x,y)*g y) * f x := by
      dsimp [J,G]; rw [map_mul]; ring
    simp only [he, integral_mul_const, integral_conj, kernelSlot]
  refine ⟨hJ.integral_prod_left.congr (ae_of_all _ hslot), ?_⟩
  simp_rw [← hslot]
  rw [← integral_prod J hJ]
  have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := volume.prod volume)
    (f := k) (g := G) Real.HolderConjugate.two_two (by simpa using hk) (by simpa using hG)
  have hGint : (∫ p, ‖G p‖^2 ∂volume.prod volume) = (∫ t, ‖f t‖^2) * ∫ u, ‖g u‖^2 := by
    simpa only [G, norm_mul, mul_pow, RCLike.norm_conj] using
      (integral_prod_mul (μ := volume) (ν := volume) (fun t => ‖f t‖^2) (fun u => ‖g u‖^2))
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, hGint, Real.sqrt_mul (integral_nonneg (fun _ => sq_nonneg _))] at hcs
  calc
    _ ≤ ∫ p, ‖J p‖ ∂volume.prod volume := norm_integral_le_integral_norm _
    _ = ∫ p, ‖k p‖ * ‖G p‖ ∂volume.prod volume := by simp only [J, norm_mul, RCLike.norm_conj]
    _ ≤ _ := by simpa [squareMean, mul_assoc] using hcs

private theorem Krow_bound {N : ℕ} [NeZero N] {α β σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ)
    (hα' : α < 1/2) (hβ' : β < 1/2) (hσ' : σ < 1/2)
    {h : ContourFun} {f : ℝ → ℂ} (h1 : MemLp h.1 2) (h2 : MemLp h.2 2) (hf : MemLp f 2) :
    let m := fun τ => squareMean (volume.prod volume) (fun p : ℝ × ℝ => KkernelC N (onLine σ p.1) (onLine τ p.2))
    ‖∫ t, starRingEnd ℂ (TapplyKernel (KkernelC N) α β (onLine σ t) h) * f t‖ ≤
      (m α * squareMean volume h.1 + m β * squareMean volume h.2) * squareMean volume f := by
  dsimp only
  let k := fun τ (p : ℝ × ℝ) => KkernelC N (onLine σ p.1) (onLine τ p.2)
  have ha := kernelSlot_bound (memLp_KkernelC_two (N := N) hσ hα hσ' hα') hf h1
  have hb := kernelSlot_bound (memLp_KkernelC_two (N := N) hσ hβ hσ' hβ') hf h2
  have hrow (t : ℝ) : starRingEnd ℂ (TapplyKernel (KkernelC N) α β (onLine σ t) h) * f t =
      kernelSlot (k α) f h.1 t + kernelSlot (k β) f h.2 t := by
    simp only [TapplyKernel,map_add,add_mul,kernelSlot,k]
  simp_rw [hrow]
  rw [integral_add ha.1 hb.1]
  exact (norm_add_le _ _).trans ((add_le_add ha.2 hb.2).trans_eq (by ring))

/-- The Hilbert–Schmidt estimate on the original iterated quadratic form for
every pair of square-integrable contour inputs. -/
theorem norm_KquadFormBlockC_le_L2 {N : ℕ} [NeZero N] {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ContourFun, MemLp h.1 2 → MemLp h.2 2 →
      ‖KquadFormBlockC N α β h‖ ≤ C * ((∫ t, ‖h.1 t‖^2) + ∫ t, ‖h.2 t‖^2) := by
  let m := fun σ τ => squareMean (volume.prod volume) (fun p : ℝ × ℝ => KkernelC N (onLine σ p.1) (onLine τ p.2))
  have hm (σ τ : ℝ) : 0 ≤ m σ τ := Real.sqrt_nonneg _
  refine ⟨m α α + m α β + m β α + m β β, by linarith [hm α α, hm α β, hm β α, hm β β], ?_⟩
  intro h h1 h2
  have ha := Krow_bound (N := N) hα hβ hα hα' hβ' hα' h1 h2 h1
  have hb := Krow_bound (N := N) hα hβ hβ hα' hβ' hβ' h1 h2 h2
  unfold KquadFormBlockC TquadFormKernel
  apply (norm_add_le _ _).trans ((add_le_add ha hb).trans ?_)
  let A := squareMean volume h.1
  let B := squareMean volume h.2
  have hA : A^2 = ∫ t, ‖h.1 t‖^2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hB : B^2 = ∫ t, ‖h.2 t‖^2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  rw [← hA, ← hB]
  change (m α α * A + m α β * B) * A + (m β α * A + m β β * B) * B ≤ _
  have hAB : A*B ≤ A^2+B^2 := by nlinarith [sq_nonneg (A-B),sq_nonneg A,sq_nonneg B]
  calc
    _ = m α α * A^2 + m α β * (A*B) + m β α * (A*B) + m β β * B^2 := by ring
    _ ≤ m α α*(A^2+B^2) + m α β*(A^2+B^2) + m β α*(A^2+B^2) + m β β*(A^2+B^2) := by
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg B)) (hm α α))
        (mul_le_mul_of_nonneg_left hAB (hm α β))) (mul_le_mul_of_nonneg_left hAB (hm β α)))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg A)) (hm β β))
    _ = _ := by ring

end BandCollapse
