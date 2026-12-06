import EnergyMatrixBound

/-! # Energy formulas on the physical interpolation grid -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace BandCollapse

/-- On a positive input the physical derivative and the square-root
normalised derivative yield the same energy density at differentiability
points of the physical window. -/
private theorem physical_deriv_density {f : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hf : DifferentiableAt ℝ f u) :
    u^3 * (deriv (fun x => f x / Real.sqrt x) u)^2 = (f u/2-u*deriv f u)^2 := by
  have hd := (hf.hasDerivAt.div (Real.hasDerivAt_sqrt hu.ne') (Real.sqrt_pos.mpr hu).ne').deriv
  change deriv (fun x => f x / Real.sqrt x) u = _ at hd
  rw [hd]
  have hs := Real.sq_sqrt hu.le
  have hroot := (Real.sqrt_pos.mpr hu).ne'
  generalize Real.sqrt u = r at hs hroot ⊢
  generalize f u = v
  generalize deriv f u = d
  rw [← hs]
  field_simp
  ring

/-- Energy of the lower numerical window from its physical samples. The
a.e. argument applies on an entire piecewise linear mesh, including its
knots. -/
theorem physical_window_energy {N α β a b : ℝ} {f : ℝ → ℝ} {L : NNReal} (ha : 0 < a)
    (hf : LipschitzWith L f) (hs : ∀ x, x ∉ Set.Icc a b → f x = 0) :
    (∫ u, rieszIntervalWeight N α β a u * (deriv (fun x => f x/Real.sqrt x) u)^2) =
    ∫ u in Set.Icc a b, (N*u)^(2*α)/(1+(N*u)^(-2*(β-α))) * (f u/2-u*deriv f u)^2 := by
  let ψ := fun x => f x/Real.sqrt x
  have ht : tsupport ψ ⊆ Set.Icc a b := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra h
    exact hx (by simp [ψ,hs x h])
  have hzero (x : ℝ) (hx : x ∉ Set.Icc a b) : deriv ψ x = 0 :=
    deriv_of_notMem_tsupport (fun h => hx (ht h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc a b) (μ := volume)
    (f := fun u => rieszIntervalWeight N α β a u*(deriv ψ u)^2) (fun u hu => by simp [hzero u hu])]
  apply setIntegral_congr_ae measurableSet_Icc
  filter_upwards [hf.ae_differentiableAt (μ := volume)] with u hu hI
  have he := physical_deriv_density (ha.trans_le hI.1) hu
  change rieszIntervalWeight N α β a u * (deriv (fun x => f x/Real.sqrt x) u)^2 = _
  rw [← he]
  simp only [rieszIntervalWeight,max_eq_right hI.1]
  ring

/-- The lower-window energy in the coordinate m = Nu used by the
certification script, with its factor 1/N from the change of variables. -/
theorem physical_sample_grid_energy {N α β a b : ℝ} {B : ℝ → ℝ} {L : NNReal}
    (hN : 0 < N) (ha : 0 < a) (hab : a ≤ b) (hB : LipschitzWith L B)
    (hs : ∀ m, m ∉ Set.Icc a b → B m = 0) :
    let f := fun u => B (N*u)
    (∫ u, rieszIntervalWeight N α β (a/N) u * (deriv (fun x => f x/Real.sqrt x) u)^2) =
      N⁻¹ * ∫ m in Set.Icc a b, m^(2*α)/(1+m^(-2*(β-α))) * (B m/2-m*deriv B m)^2 := by
  dsimp only
  have hm : LipschitzWith ‖N‖₊ (fun x : ℝ => N*x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [Real.dist_eq,← mul_sub,abs_mul,Real.norm_eq_abs]
  have hs' (u : ℝ) (hu : u ∉ Set.Icc (a/N) (b/N)) : B (N*u) = 0 := by
    apply hs
    intro h
    apply hu
    exact ⟨(div_le_iff₀ hN).2 (mul_comm N u ▸ h.1),(le_div_iff₀ hN).2 (mul_comm N u ▸ h.2)⟩
  rw [physical_window_energy (N := N) (α := α) (β := β) (f := fun x => B (N*x)) (div_pos ha hN) (hB.comp hm) hs']
  let F := fun m : ℝ => m^(2*α)/(1+m^(-2*(β-α))) * (B m/2-m*deriv B m)^2
  have he (u : ℝ) : (N*u)^(2*α)/(1+(N*u)^(-2*(β-α))) *
      (B (N*u)/2-u*deriv (fun x => B (N*x)) u)^2 = F (N*u) := by
    rw [deriv_comp_mul_left]; dsimp [F]; ring
  simp_rw [he]
  change (∫ u in Set.Icc (a/N) (b/N), F (N*u)) = N⁻¹ * ∫ m in Set.Icc a b, F m
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (div_le_div_of_nonneg_right hab hN.le),
    intervalIntegral.integral_comp_mul_left F hN.ne']
  rw [show N*(a/N)=a by field_simp,show N*(b/N)=b by field_simp,intervalIntegral.integral_of_le hab,
    integral_Icc_eq_integral_Ioc]
  rfl

end BandCollapse
