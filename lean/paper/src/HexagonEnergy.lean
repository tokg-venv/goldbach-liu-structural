import HexagonMatrix
import CertificateWindowEnergy

/-! # Energy bounds for the localized Hexagon test -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace BandCollapse

/-- Finite-interval form of the physical Riesz energy for an arbitrary
compactly supported window. The derivative vanishes off the support. -/
private theorem riesz_energy_local {a b : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hs : ∀ x, x ∉ Set.Icc a b → g x=0) (N α β : ℝ) :
    rieszWindowEnergy N α β g = (1/(2*Real.pi))*
      ∫ u, rieszIntervalWeight N α β a u * (deriv (fun x => g x/Real.sqrt x) u)^2 := by
  let ψ := fun x => g x/Real.sqrt x
  have ht : tsupport ψ ⊆ Set.Icc a b := closure_minimal (fun x hx => by
    by_contra h; exact hx (by simp [ψ,hs x h])) isClosed_Icc
  have hz (u : ℝ) (hu : u ∉ Set.Icc a b) : deriv ψ u=0 := deriv_of_notMem_tsupport (fun h => hu (ht h))
  unfold rieszWindowEnergy
  congr 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0:ℝ))
    (μ := volume) (f := fun x => rieszIntervalWeight N α β a x*(deriv ψ x)^2) (by
      intro x hx; rw [hz x (fun h => hx (ha.trans_le h.1))]; ring)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  change _*(deriv ψ u)^2 = _*(deriv ψ u)^2
  by_cases hu : u ∈ Set.Icc a b
  · simp [rieszIntervalWeight,max_eq_right hu.1]
  · simp [hz u hu]

/-- At the paper's line α=1/log N the scale weight on m ≤ N is uniformly
at most exp 2, independently of the scale and of the second line. -/
theorem hexagon_weight_le_exp_two {N m : ℝ} (hn : 1 < N) (hm : 0 < m) (hmN : m ≤ N) (β : ℝ) :
    m^(2*(1/Real.log N))/(1+m^(-2*(β-1/Real.log N))) ≤ Real.exp 2 := by
  have hl := Real.log_pos hn
  have hw := Real.rpow_le_rpow hm.le hmN (by positivity : 0 ≤ 2*(1/Real.log N))
  have htop : N^(2*(1/Real.log N))=Real.exp 2 := by
    rw [Real.rpow_def_of_pos (by linarith)]
    congr 1; field_simp
  calc
    _ ≤ m^(2*(1/Real.log N)) := div_le_self (Real.rpow_nonneg hm.le _) (le_add_of_nonneg_right (Real.rpow_nonneg hm.le _))
    _ ≤ _ := hw.trans htop.le

/-- For a bump supported on [a,b] in [M,2M] of length at most H, with
height ≤1 and slope ≤1/H, the squared norm is O(M²/(NH)). -/
theorem hexagon_lower_window_energy {N H M a b β : ℝ} {B : ℝ → ℝ}
    (hN : 1 < N) (hH : 0 < H) (hHM : H ≤ M) (ha : M ≤ a) (hab : a ≤ b) (hb : b ≤ 2*M)
    (hbN : b ≤ N) (hlen : b-a ≤ H)
    (hs : ∀ m, m ∉ Set.Icc a b → B m=0)
    (hB : ∀ m ∈ Set.Icc a b, |B m| ≤ 1 ∧ |deriv B m| ≤ 1/H)
    (hC : ContDiff ℝ 1 B) :
    rieszWindowEnergy N (1/Real.log N) β (fun u => B (N*u)) ≤
      (25*Real.exp 2/(8*Real.pi))*M^2/(N*H) := by
  have hn : 0 < N := by linarith
  have hM := hH.trans_le hHM
  have ha0 := hM.trans_le ha
  have sup (u : ℝ) (hu : u ∉ Set.Icc (a/N) (b/N)) : B (N*u)=0 := by
    apply hs
    exact fun hh => hu ⟨(div_le_iff₀ hn).mpr (mul_comm N u ▸ hh.1),(le_div_iff₀ hn).mpr (mul_comm N u ▸ hh.2)⟩
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc hs) hC (by simp)
  rw [riesz_energy_local (div_pos ha0 hn) sup,physical_sample_grid_energy hn ha0 hab hL hs]
  let W := fun m : ℝ => m^(2*(1/Real.log N))/(1+m^(-2*(β-1/Real.log N)))
  let D := fun m : ℝ => B m/2-m*deriv B m
  have hwb (m : ℝ) (hm : m ∈ Set.Icc a b) : W m ≤ Real.exp 2 :=
    hexagon_weight_le_exp_two hN (ha0.trans_le hm.1) (hm.2.trans hbN) β
  have hdb (m : ℝ) (hm : m ∈ Set.Icc a b) : |D m| ≤ 5*M/(2*H) := by
    have hh := hB m hm
    have h := abs_sub (B m/2) (m*deriv B m)
    rw [abs_div,abs_mul,abs_of_pos (ha0.trans_le hm.1),abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    have he := mul_le_mul (hm.2.trans hb) hh.2 (abs_nonneg _) (by positivity : 0 ≤ 2*M)
    apply h.trans
    calc
      _ ≤ 1/2 + 2*M*(1/H) := add_le_add (div_le_div_of_nonneg_right hh.1 (by norm_num)) he
      _ ≤ _ := by field_simp; linarith
  have hc : ContinuousOn W (Set.Icc a b) := by
    have hp (u : ℝ) (hu : u ∈ Set.Icc a b) : 0 < u := ha0.trans_le hu.1
    exact (continuousOn_id.rpow_const (fun u hu => Or.inl (hp u hu).ne')).div
      (continuousOn_const.add (continuousOn_id.rpow_const (fun u hu => Or.inl (hp u hu).ne')))
      (fun u hu => (add_pos zero_lt_one (Real.rpow_pos_of_pos (hp u hu) _)).ne')
  have hD : Continuous D := (hC.continuous.div_const 2).sub (continuous_id.mul (hC.continuous_deriv (by simp)))
  have hi : IntegrableOn (fun m => W m*(D m)^2) (Set.Icc a b) volume :=
    (hc.mul (hD.pow 2).continuousOn).integrableOn_compact isCompact_Icc
  let C := Real.exp 2*(5*M/(2*H))^2
  have hu : (∫ m in Set.Icc a b, W m*(D m)^2) ≤ H*C := by
    calc
      _ ≤ ∫ _ in Set.Icc a b, C := setIntegral_mono_on hi (continuousOn_const.integrableOn_compact isCompact_Icc)
        measurableSet_Icc (fun m hm => mul_le_mul (hwb m hm)
          (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hdb m hm) 2)
          (sq_nonneg _) (Real.exp_pos 2).le)
      _ = (b-a)*C := by rw [setIntegral_const,Real.volume_real_Icc_of_le hab,smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hlen (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  calc
    _ ≤ (1/(2*Real.pi))*(N⁻¹*(H*C)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hn.le)) (by positivity)
    _ = _ := by dsimp [C]; field_simp; ring

/-- An explicit upper bound for the squared norm of the fixed upper
window, independent of both N and the second contour line. -/
def hexagonUpperEnergy (g : ℝ → ℝ) : ℝ :=
  (Real.exp 4/(2*Real.pi)) * ∫ u in Set.Icc (4/5:ℝ) (6/5), (g u/2-u*deriv g u)^2

theorem hexagon_upper_window_energy {N β : ℝ} (hN : 2 ≤ N) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hs : ∀ u, u ∉ Set.Icc (4/5:ℝ) (6/5) → g u=0) :
    rieszWindowEnergy N (1/Real.log N) β g ≤ hexagonUpperEnergy g := by
  have ha : (0:ℝ)<4/5 := by norm_num
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc hs) hg (by simp)
  rw [riesz_energy_local ha hs,physical_window_energy ha hL hs]
  let W := fun u : ℝ => (N*u)^(2*(1/Real.log N))/(1+(N*u)^(-2*(β-1/Real.log N)))
  let D := fun u : ℝ => g u/2-u*deriv g u
  have hn : 0<N := by linarith
  have hl := Real.log_pos (by linarith : 1<N)
  have hp (u : ℝ) (hu : u ∈ Set.Icc (4/5:ℝ) (6/5)) : 0<N*u := mul_pos hn (ha.trans_le hu.1)
  have hw (u : ℝ) (hu : u ∈ Set.Icc (4/5:ℝ) (6/5)) : W u ≤ Real.exp 4 := by
    have hpow := Real.rpow_le_rpow (hp u hu).le
      (show N*u ≤ N^2 by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) hn.le)
      (show 0 ≤ 2*(1/Real.log N) by positivity)
    apply (div_le_self (Real.rpow_nonneg (hp u hu).le _) (le_add_of_nonneg_right (Real.rpow_nonneg (hp u hu).le _))).trans
    apply hpow.trans
    rw [Real.rpow_def_of_pos (sq_pos_of_pos hn),Real.log_pow]
    apply le_of_eq; congr 1; push_cast; field_simp; ring
  have hc : ContinuousOn W (Set.Icc (4/5:ℝ) (6/5)) := by
    have hnu : Continuous (fun u : ℝ => N*u) := continuous_const.mul continuous_id
    exact (hnu.continuousOn.rpow_const fun u hu => Or.inl (hp u hu).ne').div
      (continuousOn_const.add (hnu.continuousOn.rpow_const fun u hu => Or.inl (hp u hu).ne'))
      (fun u hu => (add_pos zero_lt_one (Real.rpow_pos_of_pos (hp u hu) _)).ne')
  have hD : Continuous D := (hg.continuous.div_const 2).sub (continuous_id.mul (hg.continuous_deriv (by simp)))
  unfold hexagonUpperEnergy
  rw [show Real.exp 4/(2*Real.pi)=1/(2*Real.pi)*Real.exp 4 by ring,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_const_mul]
  apply setIntegral_mono_on (hc.mul (hD.pow 2).continuousOn |>.integrableOn_compact isCompact_Icc)
    ((continuous_const.mul (hD.pow 2)).continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
  exact fun u hu => mul_le_mul_of_nonneg_right (hw u hu) (sq_nonneg _)

/-- The analytic half of the single-shift bias estimate. The displayed
constant depends only on the fixed upper window. -/
theorem hexagon_bias_norm_estimate {N : ℕ} [NeZero N] {H M a b β : ℝ} {B g : ℝ → ℝ}
    (hN : 2<N) (hH : 0<H) (hHM : H≤M) (ha : M≤a) (hab : a≤b)
    (hb : b≤2*M) (hM : M<(N:ℝ)/20) (hlen : b-a≤H)
    (hβ : 1/Real.log (N:ℝ)<β) (hβ' : β<1/2)
    (hB : ContDiff ℝ (⊤ : ℕ∞) B) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hs : ∀ m, m ∉ Set.Icc a b → B m=0)
    (hval : ∀ m ∈ Set.Icc a b, |B m|≤1 ∧ |deriv B m|≤1/H)
    (hsg : ∀ u, u ∉ Set.Icc (4/5:ℝ) (6/5) → g u=0)
    (hplateau : ∀ u ∈ Set.Icc (9/10:ℝ) (11/10), g u=1) :
    let hα : 0<1/Real.log (N:ℝ) := one_div_pos.mpr (Real.log_pos (by exact_mod_cast (show 1<N by omega)))
    |hexagonBias N B| ≤ (Real.sqrt (hexagonUpperEnergy g) * Real.sqrt (25*Real.exp 2/(8*Real.pi))) *
      M * Real.sqrt ((N:ℝ)/H) * ‖hardyResidualOperator N hα (hα.trans hβ) (hβ.trans hβ') hβ'‖ := by
  dsimp only
  have hn : 2<(N:ℝ) := by exact_mod_cast hN
  have hn1 : 1<(N:ℝ) := by linarith
  have hn0 : 0<(N:ℝ) := by linarith
  have ht := hH.trans_le hHM
  have hα : 0<1/Real.log (N:ℝ) := one_div_pos.mpr (Real.log_pos hn1)
  let f := fun u : ℝ => B (N*u)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := hB.comp (contDiff_const.mul contDiff_id)
  have hs' (u : ℝ) (hu : u ∉ Set.Icc (a/N) (b/N)) : f u=0 := by
    apply hs
    exact fun hh => hu ⟨(div_le_iff₀ hn0).mpr (mul_comm (N:ℝ) u ▸ hh.1),(le_div_iff₀ hn0).mpr (mul_comm (N:ℝ) u ▸ hh.2)⟩
  have eqB : (fun m : ℝ => f (m/N))=B := by funext m; dsimp [f]; field_simp
  have hm := hexagon_bias_le_hardy_norm hN hα (hα.trans hβ) (hβ.trans hβ') hβ' hβ
    (div_pos (ht.trans_le ha) hn0) (div_le_div_of_nonneg_right hab hn0.le)
    ((div_le_iff₀ hn0).mpr (by linarith)) hf hg hs' hsg hplateau
  rw [eqB] at hm
  have hu := hexagon_upper_window_energy (β := β) hn.le (hg.of_le (by simp)) hsg
  have hl := hexagon_lower_window_energy (β := β) hn1 hH hHM ha hab hb (by linarith) hlen hs hval (hB.of_le (by simp))
  let T := ‖hardyResidualOperator N hα (hα.trans hβ) (hβ.trans hβ') hβ'‖
  let C := 25*Real.exp 2/(8*Real.pi)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ht0 : 0 ≤ T := norm_nonneg (hardyResidualOperator N hα (hα.trans hβ) (hβ.trans hβ') hβ')
  apply hm.trans
  calc
    _ ≤ (N:ℝ)*(T*Real.sqrt (hexagonUpperEnergy g)*Real.sqrt (C*M^2/((N:ℝ)*H))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) ht0)
        (Real.sqrt_le_sqrt hl) (Real.sqrt_nonneg _) (mul_nonneg ht0 (Real.sqrt_nonneg _))) hn0.le
    _ = _ := by
      rw [Real.sqrt_div (mul_nonneg hC (sq_nonneg _)),Real.sqrt_mul hC,Real.sqrt_sq ht.le,
        Real.sqrt_mul hn0.le,Real.sqrt_div hn0.le]
      have hsN := Real.sq_sqrt hn0.le
      have hpN := Real.sqrt_pos.mpr hn0
      have hpH := Real.sqrt_pos.mpr hH
      change _ = (Real.sqrt (hexagonUpperEnergy g)*Real.sqrt C)*M*(Real.sqrt (N:ℝ)/Real.sqrt H)*T
      field_simp
      linear_combination -(T*Real.sqrt (hexagonUpperEnergy g)*Real.sqrt C)*hsN


end BandCollapse
