import VariationalGreen
import RieszWindowShifts

/-! # Green representatives of the physical arithmetic and model functionals -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace BandCollapse

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

local instance : CompleteSpace (dirichletEnergySpace μ) := by
  unfold dirichletEnergySpace
  exact ContinuousLinearMap.isClosed_ker _ |>.completeSpace_coe

private theorem continuous_mass_Iic [NullSingletonClass μ] :
    Continuous (fun x => μ.real (Set.Iic x)) := by
  have h (x : ℝ) : (∫ _ in Set.Iic x, (1:ℝ) ∂μ) = μ.real (Set.Iic x) := by simp
  simp_rw [← h]
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hI : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Set.Iic (x+1)) μ := (integrable_const _).integrableOn
  exact (hI.continuousOn_Iic_primitive_Iic x (by simp)).continuousAt (Iic_mem_nhds (by linarith))

theorem continuous_greenEvaluation [NullSingletonClass μ] : Continuous (greenEvaluation μ) := by
  let G := greenEvaluation μ
  let H := fun x => μ.real (Set.Iic x)
  let D := μ.real Set.univ
  have hG (x y : ℝ) : ‖G x-G y‖^2 =
      H x - H x*H x/D + (H y - H y*H y/D) - 2*(H (min x y)-H x*H y/D) := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right]
    simp only [G,greenEvaluation_gram,min_self,H,D,min_comm y x]; ring
  refine continuous_iff_continuousAt.mpr fun x => ?_
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hv : Continuous (fun y => H y-H y*H y/D + (H x-H x*H x/D) -
      2*(H (min y x)-H y*H x/D)) := by have hH : Continuous H := continuous_mass_Iic μ; fun_prop
  have hlim := Real.continuous_sqrt.continuousAt.comp (hv.continuousAt (x := x))
  have hzero : H x-H x*H x/D + (H x-H x*H x/D) - 2*(H (min x x)-H x*H x/D) = 0 := by rw [min_self]; ring
  change Tendsto (fun y => ‖G y-G x‖) (𝓝 x) (𝓝 0)
  simpa only [Function.comp_def,← hG,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using hlim.tendsto

/-- Point evaluation of the physical window g(u)=√u ψ(u) in derivative
coordinates of the Dirichlet space. -/
def windowEvaluation (x : ℝ) : dirichletEnergySpace μ := Real.sqrt x • greenEvaluation μ x

def greenWindow (v : dirichletEnergySpace μ) (x : ℝ) : ℝ :=
  Real.sqrt x * ∫ y in Set.Iic x, (v : Lp ℝ 2 μ) y ∂μ

private theorem inner_energy_smul (a : ℝ) (v w : dirichletEnergySpace μ) :
    inner ℝ (a • v) w = a * inner ℝ v w := real_inner_smul_left v w a

private theorem windowEvaluation_inner (x : ℝ) (v : dirichletEnergySpace μ) :
    inner ℝ (windowEvaluation μ x) v = greenWindow μ v x := by
  unfold windowEvaluation greenWindow
  rw [inner_energy_smul,greenEvaluation_inner]

/-- Finite linear combination of point evaluations carrying the two signed
von Mangoldt shift classes of the arithmetic term. -/
def arithmeticGreenLoad (N M Lp Lm : ℕ) (f : ℝ → ℝ) : dirichletEnergySpace μ :=
  (1/(N:ℝ)) • ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m.Coprime N),
    ((ArithmeticFunction.vonMangoldt m:ℝ)*f ((m:ℝ)/N)) •
      ((∑ j ∈ Finset.Icc 1 Lp, (ArithmeticFunction.vonMangoldt (m+j*N):ℝ) •
        windowEvaluation μ (((m+j*N:ℕ):ℝ)/N)) -
       ∑ j ∈ Finset.Icc 1 Lm, (ArithmeticFunction.vonMangoldt (j*N-m):ℝ) •
        windowEvaluation μ (((j*N-m:ℕ):ℝ)/N))

theorem arithmeticGreenLoad_inner (N M Lp Lm : ℕ) (f : ℝ → ℝ) (v : dirichletEnergySpace μ) :
    inner ℝ (arithmeticGreenLoad μ N M Lp Lm f) v = lambdaSum N M Lp Lm f (greenWindow μ v) := by
  simp only [arithmeticGreenLoad,lambdaSum,inner_energy_smul,sum_inner,inner_sub_left,windowEvaluation_inner]

/-- Signed translated and reflected point evaluations, integrated against
the first physical window and summed with the singular series weights. -/
def modelGreenLoad (N K : ℕ) (f : ℝ → ℝ) : dirichletEnergySpace μ :=
  ∑ k ∈ Finset.Icc 1 K, (singularSeries (k*N)) • ∫ u,
    f u • (windowEvaluation μ (u+k) - windowEvaluation μ (k-u))

theorem modelGreenLoad_inner [NullSingletonClass μ] (N K : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (hs : HasCompactSupport f) (v : dirichletEnergySpace μ) :
    inner ℝ (modelGreenLoad μ N K f) v = modelSum N K (fun k => Jfun f (greenWindow μ v) k) := by
  have he : Continuous (windowEvaluation μ) := Real.continuous_sqrt.smul (continuous_greenEvaluation μ)
  have hi (k : ℕ) : Integrable (fun u : ℝ => f u • (windowEvaluation μ (u+k) - windowEvaluation μ (k-u))) := by
    apply (hf.smul ((he.comp (continuous_id.add continuous_const)).sub (he.comp (continuous_const.sub continuous_id)))).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (K := tsupport f) hs
    intro u hu; simp [image_eq_zero_of_notMem_tsupport hu]
  simp only [modelGreenLoad,modelSum,sum_inner,inner_energy_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [real_inner_comm,← integral_inner (hi k)]
  apply integral_congr_ae
  filter_upwards with u
  rw [real_inner_comm,inner_energy_smul,inner_sub_left,windowEvaluation_inner,windowEvaluation_inner]

/-- Exact constrained supremum of the arithmetic-minus-model form on
the unit Dirichlet ball, when the model functional must vanish. -/
theorem physical_green_supremum [NullSingletonClass μ] (N M Lp Lm K : ℕ) {f : ℝ → ℝ}
    (hf : Continuous f) (hs : HasCompactSupport f) :
    let A := arithmeticGreenLoad μ N M Lp Lm f
    let B := modelGreenLoad μ N K f
    sSup {q : ℝ | ∃ v : dirichletEnergySpace μ,
      modelSum N K (fun j => Jfun f (greenWindow μ v) j) = 0 ∧ ‖v‖ ≤ 1 ∧
      q = (lambdaSum N M Lp Lm f (greenWindow μ v) - modelSum N K (fun j => Jfun f (greenWindow μ v) j))^2} =
      inner ℝ A A - (inner ℝ A B)^2 / inner ℝ B B := by
  dsimp only
  rw [← dirichlet_green_supremum]
  congr 1
  ext x
  constructor <;> rintro ⟨v,hz,hn,hq⟩ <;> refine ⟨v,?_,hn,?_⟩
  · rwa [modelGreenLoad_inner μ N K hf hs]
  · rwa [arithmeticGreenLoad_inner,← sub_zero (lambdaSum _ _ _ _ _ _),← hz]
  · rwa [← modelGreenLoad_inner μ N K hf hs]
  · rwa [← modelGreenLoad_inner μ N K hf hs,hz,sub_zero,← arithmeticGreenLoad_inner]

/-- Pairwise Green kernel for the physical point evaluations, including
the two square-root factors carried by the windows. -/
theorem windowEvaluation_gram (x y : ℝ) :
    inner ℝ (windowEvaluation μ x) (windowEvaluation μ y) =
    Real.sqrt x*Real.sqrt y*(μ.real (Set.Iic (min x y)) -
      μ.real (Set.Iic x)*μ.real (Set.Iic y)/μ.real Set.univ) := by
  unfold windowEvaluation
  rw [inner_energy_smul,real_inner_comm,inner_energy_smul,real_inner_comm (greenEvaluation μ x) (greenEvaluation μ y),
    greenEvaluation_gram]
  ring

end BandCollapse
