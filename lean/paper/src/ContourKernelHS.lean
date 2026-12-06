import PFiniteRank
import KAppendixQuadraticContinuity

/-! # Hilbert–Schmidt kernels for the diagonal and complete residual blocks -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

/-- The D kernel is Hilbert–Schmidt on arbitrary positive vertical lines. -/
theorem memLp_DkernelC_two {N : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    MemLp (fun p : ℝ × ℝ => DkernelC N (onLine α p.1) (onLine β p.2)) 2 (volume.prod volume) := by
  let W := fun (p : ℝ × ℝ) => onLine α p.1 + starRingEnd ℂ (onLine β p.2)
  have hcW : Continuous W := by unfold W onLine; fun_prop
  have hRe (p : ℝ × ℝ) : (W p).re = α+β := by simp [W,onLine]
  have hDN := (continuousOn_DN N).comp_continuous hcW (fun p => by change 0 < (W p).re; rw [hRe]; linarith)
  have hd (p : ℝ × ℝ) : 1+starRingEnd ℂ (onLine β p.2) ≠ 0 := by
    simpa only [map_add,map_one,map_ne_zero] using (show starRingEnd ℂ (1+onLine β p.2) ≠ 0 from
      (map_ne_zero _).mpr (one_add_onLine_ne hβ.le _))
  have hcont : Continuous (fun p : ℝ × ℝ => DkernelC N (onLine α p.1) (onLine β p.2)) :=
    hDN.neg.div (by unfold onLine; fun_prop) (fun p => mul_ne_zero (one_add_onLine_ne hα.le _) (hd p))
  let v := fun σ t => ‖(1+onLine σ t)⁻¹‖
  have hv {σ : ℝ} (hσ : 0 < σ) : MemLp (v σ) 2 := by
    simpa [v,norm_lineKernel,onLine,add_assoc] using (memLp_lineKernel (sigma := σ) (by linarith) 1).norm
  have H := (memLp_two_mul_prod (hv hα) (hv hβ)).const_mul (DNmajorant N (α+β))
  apply H.mono' hcont.aestronglyMeasurable
  filter_upwards with p
  have hden : ‖1+starRingEnd ℂ (onLine β p.2)‖ = ‖1+onLine β p.2‖ := by
    rw [← map_one (starRingEnd ℂ),← map_add,RCLike.norm_conj,map_one]
  have hu := norm_DN_le (N := N) (σ := (α+β)/2) (w := W p) (by linarith) (by rw [hRe]; ring)
  rw [show 2*((α+β)/2)=α+β by ring] at hu
  simp only [DkernelC,norm_div,norm_neg,norm_mul,hden,v,norm_inv]
  rw [div_eq_mul_inv,mul_inv_rev]
  exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (by ring)

/-- Hilbert–Schmidt integrability of the complete analytically continued residual
kernel holds on each pair of vertical lines in the open Beta region. -/
theorem memLp_residualKernel_two {N : ℕ} [NeZero N] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hα' : α < 1/2) (hβ' : β < 1/2) :
    MemLp (fun p : ℝ × ℝ => kernel N (KNc N) (onLine α p.1) (onLine β p.2)) 2 (volume.prod volume) := by
  have he (s z : ℂ) : kernel N (KNc N) s z = Pkernel N s z + DkernelC N s z + KkernelC N s z := by
    unfold Pkernel DkernelC KkernelC kernel
    ring
  simp_rw [he]
  exact ((memLp_Pkernel_two (N := N) hα hβ).add (memLp_DkernelC_two (N := N) hα hβ)).add
    (memLp_KkernelC_two (N := N) hα hβ hα' hβ')

end BandCollapse
