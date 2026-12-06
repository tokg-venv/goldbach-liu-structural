import CertificateWindowEnergy

/-! # Finite nodal windows for interval certificates -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace BandCollapse

/-- The increment contributed by one edge with slope one. -/
private def meshRamp (a b u : ℝ) : ℝ := max 0 (min u b - a)

/-- Linear interpolation on the ordered nodes, extended by the endpoint
values outside the mesh. For the certificate both endpoint values are zero. -/
def nodalWindow (x v : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => v 0
  | n+1, u => nodalWindow x v n u +
      (v (n+1)-v n)/(x (n+1)-x n) * meshRamp (x n) (x (n+1)) u

private theorem meshRamp_zero {a b u : ℝ} (h : u ≤ a) : meshRamp a b u = 0 :=
  max_eq_left (sub_nonpos.mpr ((min_le_left ..).trans h))

private theorem meshRamp_full {a b u : ℝ} (hab : a ≤ b) (hu : b ≤ u) : meshRamp a b u = b-a := by
  simp [meshRamp,min_eq_right hu, max_eq_right (sub_nonneg.mpr hab)]

/-- Each finite mesh defines a globally Lipschitz window. -/
theorem nodalWindow_lipschitz (x v : ℕ → ℝ) (n : ℕ) :
    ∃ L : NNReal, LipschitzWith L (nodalWindow x v n) := by
  induction n with
  | zero => exact ⟨0,LipschitzWith.const _⟩
  | succ n ih =>
    obtain ⟨L,hL⟩ := ih
    let d := (v (n+1)-v n)/(x (n+1)-x n)
    have ramp : LipschitzWith 1 (meshRamp (x n) (x (n+1))) := by
      apply LipschitzWith.const_max
      have h := (LipschitzWith.id.min_const (x (n+1))).sub (LipschitzWith.const (x n))
      simpa using h
    have mul : LipschitzWith ‖d‖₊ (fun z : ℝ => d*z) := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simp [Real.dist_eq,← mul_sub,abs_mul,Real.norm_eq_abs]
    exact ⟨_,hL.add (mul.comp ramp)⟩

/-- Constant left extension of the nodal interpolant. -/
theorem nodalWindow_left {x v : ℕ → ℝ} {n : ℕ} {u : ℝ}
    (hx : StrictMonoOn x (Set.Iic n)) (hu : u ≤ x 0) : nodalWindow x v n u = v 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : x 0 ≤ x n := hx.monotoneOn (by simp) (by simp) (Nat.zero_le _)
    simp [nodalWindow,meshRamp_zero (hu.trans h),ih (hx.mono (Set.Iic_subset_Iic.mpr (Nat.le_succ n)))]

/-- Constant right extension of the nodal interpolant. -/
theorem nodalWindow_right {x v : ℕ → ℝ} {n : ℕ} {u : ℝ}
    (hx : StrictMonoOn x (Set.Iic n)) (hu : x n ≤ u) : nodalWindow x v n u = v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : x n < x (n+1) := hx (by simp) (by simp) (Nat.lt_succ_self _)
    rw [nodalWindow,meshRamp_full h.le hu,ih (hx.mono (Set.Iic_subset_Iic.mpr (Nat.le_succ n))) (h.le.trans hu),
      div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')]
    ring

/-- Interpolation recovers the affine formula on the entire closed cell,
including either shared endpoint. -/
theorem nodalWindow_on_cell {x v : ℕ → ℝ} {n i : ℕ} {u : ℝ}
    (hx : StrictMonoOn x (Set.Iic n)) (hi : i<n) (hu : u ∈ Set.Icc (x i) (x (i+1))) :
    nodalWindow x v n u = v i + (v (i+1)-v i)/(x (i+1)-x i)*(u-x i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hj := hx.mono (Set.Iic_subset_Iic.mpr (Nat.le_succ n))
    by_cases he : i=n
    · subst n
      rw [nodalWindow,nodalWindow_right hj hu.1]
      simp [meshRamp,min_eq_left hu.2,max_eq_right (sub_nonneg.mpr hu.1)]
    have h : i+1 ≤ n := by omega
    have hr : u ≤ x n := hu.2.trans (hx.monotoneOn (by change i+1 ≤ n+1; omega) (by simp) h)
    simpa only [nodalWindow,meshRamp_zero hr,mul_zero,add_zero] using ih hj (by omega)

/-- With zero endpoint values, the mesh window is supported on its closed
node interval, even when this is a single point. -/
theorem nodalWindow_supported {x v : ℕ → ℝ} {n : ℕ} (hx : StrictMonoOn x (Set.Iic n))
    (hl : v 0 = 0) (hr : v n = 0) (u : ℝ) (hu : u ∉ Set.Icc (x 0) (x n)) :
    nodalWindow x v n u = 0 := by
  by_cases h : u ≤ x 0
  · exact (nodalWindow_left hx h).trans hl
  exact (nodalWindow_right hx (le_of_not_ge (fun he => hu ⟨(lt_of_not_ge h).le,he⟩))).trans hr

/-- At each interior point the derivative equals the tabulated slope. -/
theorem nodalWindow_deriv_on_cell {x v : ℕ → ℝ} {n i : ℕ} {u : ℝ}
    (hx : StrictMonoOn x (Set.Iic n)) (hi : i<n) (hu : u ∈ Set.Ioo (x i) (x (i+1))) :
    deriv (nodalWindow x v n) u = (v (i+1)-v i)/(x (i+1)-x i) := by
  let d := (v (i+1)-v i)/(x (i+1)-x i)
  have he : nodalWindow x v n =ᶠ[𝓝 u] (fun t => v i + d*(t-x i)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
    exact nodalWindow_on_cell hx hi ⟨ht.1.le,ht.2.le⟩
  have hd := ((hasDerivAt_id u).sub_const (x i)).const_mul d |>.const_add (v i)
  simpa using he.deriv_eq.trans hd.deriv

/-- A function with a continuous formula on the interior of each cell can
be integrated cell by cell. Values assigned at the knots do not contribute. -/
private theorem mesh_integral_cells {n : ℕ} {x : ℕ → ℝ} {F : ℝ → ℝ} {G : ℕ → ℝ → ℝ}
    (hx : StrictMonoOn x (Set.Iic n))
    (hG : ∀ i<n, ContinuousOn (G i) (Set.Icc (x i) (x (i+1))))
    (hF : ∀ i<n, ∀ u ∈ Set.Ioo (x i) (x (i+1)), F u = G i u) :
    (∫ u in Set.Icc (x 0) (x n), F u) =
    ∑ i ∈ Finset.range n, ∫ u in Set.Icc (x i) (x (i+1)), G i u := by
  have hcell (i : ℕ) (hi : i<n) : x i ≤ x (i+1) :=
    hx.monotoneOn (by exact hi.le) (by exact hi) (Nat.le_succ i)
  have he (i : ℕ) (hi : i<n) : F =ᵐ[volume.restrict (Set.Ioc (x i) (x (i+1)))] G i := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,(volume.restrict (Set.Ioc (x i) (x (i+1)))).ae_ne (x (i+1))] with u hu hn
    exact hF i hi u ⟨hu.1,lt_of_le_of_ne hu.2 hn⟩
  have hiF (i : ℕ) (hi : i<n) : IntervalIntegrable F volume (x i) (x (i+1)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (hcell i hi)).mpr
    exact ((hG i hi).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self |>.congr (he i hi).symm
  have hr : x 0 ≤ x n := hx.monotoneOn (by simp) (by simp) (Nat.zero_le _)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hr,
    ← intervalIntegral.sum_integral_adjacent_intervals hiF]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := Finset.mem_range.mp hi
  rw [intervalIntegral.integral_of_le (hcell i hh),integral_Icc_eq_integral_Ioc]
  exact integral_congr_ae (he i hh)

/-- The upper-window derivative energy is the finite sum of squared
slopes times the weight integral on each cell. -/
theorem nodalWindow_slope_energy {n : ℕ} {x v : ℕ → ℝ} {W : ℝ → ℝ} (hx : StrictMonoOn x (Set.Iic n))
    (hW : Continuous W) (hl : v 0 = 0) (hr : v n = 0) :
    (∫ u, W u * (deriv (nodalWindow x v n) u)^2) =
      ∑ i ∈ Finset.range n, ((v (i+1)-v i)/(x (i+1)-x i))^2 * ∫ u in Set.Icc (x i) (x (i+1)), W u := by
  have ht : tsupport (nodalWindow x v n) ⊆ Set.Icc (x 0) (x n) :=
    closure_minimal (fun u h => by by_contra hu; exact h (nodalWindow_supported hx hl hr u hu)) isClosed_Icc
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (x 0) (x n)) (μ := volume)
    (f := fun u => W u*(deriv (nodalWindow x v n) u)^2) (fun u hu => by simp [deriv_of_notMem_tsupport (fun h => hu (ht h))])]
  simp_rw [← integral_const_mul]
  apply mesh_integral_cells hx (fun i hi => (continuous_const.mul hW).continuousOn)
  intro i hi u hu
  rw [nodalWindow_deriv_on_cell hx hi hu,mul_comm]
  rfl

/-- On the lower physical grid the Dirichlet integrand on each cell is
the weight times the square of an explicit affine function. -/
theorem nodalWindow_physical_energy {n : ℕ} {x v : ℕ → ℝ} {N α β : ℝ}
    (hx : StrictMonoOn x (Set.Iic n)) (hN : 0 < N) (ha : 0 < x 0) (hl : v 0 = 0) (hr : v n = 0) :
    let f := fun u => nodalWindow x v n (N*u)
    (∫ u, rieszIntervalWeight N α β (x 0/N) u * (deriv (fun s => f s/Real.sqrt s) u)^2) =
      N⁻¹ * ∑ i ∈ Finset.range n, ∫ m in Set.Icc (x i) (x (i+1)),
        m^(2*α)/(1+m^(-2*(β-α))) * ((v i-(v (i+1)-v i)/(x (i+1)-x i)*(x i+m))/2)^2 := by
  obtain ⟨L,hL⟩ := nodalWindow_lipschitz x v n
  have hrng : x 0 ≤ x n := hx.monotoneOn (by simp) (by simp) (Nat.zero_le _)
  dsimp only
  rw [physical_sample_grid_energy hN ha hrng hL (nodalWindow_supported hx hl hr)]
  congr 1
  apply mesh_integral_cells hx
  · intro i hi
    have hpos (y : ℝ) (hy : y ∈ Set.Icc (x i) (x (i+1))) : 0 < y := ha.trans_le
      ((hx.monotoneOn (by simp) hi.le (Nat.zero_le i)).trans hy.1)
    apply ContinuousOn.mul
    · apply ContinuousOn.div
      · exact continuousOn_id.rpow_const fun u hu => Or.inl (hpos u hu).ne'
      · exact continuousOn_const.add (continuousOn_id.rpow_const (fun u hu => Or.inl (hpos u hu).ne'))
      · exact fun u hu => (add_pos zero_lt_one (Real.rpow_pos_of_pos (hpos u hu) _)).ne'
    · fun_prop
  · intro i hi u hu
    rw [nodalWindow_on_cell hx hi ⟨hu.1.le,hu.2.le⟩,nodalWindow_deriv_on_cell hx hi hu]
    ring

end BandCollapse
