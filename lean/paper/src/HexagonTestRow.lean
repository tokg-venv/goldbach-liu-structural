import HexagonPositiveRow

/-! # Normalized smooth tests at the chosen sieve row -/
set_option autoImplicit false
open Set Filter
noncomputable section
namespace BandCollapse

/-- The large even row can be selected with a unit-bounded C∞ test whose
derivative is at most 1/H, using the same normalization at every cutoff. -/
theorem hexagon_normalized_positive_row {u : ℝ} (hu : 63<u) (drop : buchstab (u+1)<buchstab u) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ z : ℝ in atTop,
    let H := z^u
    let M := z^(u+1)
    ∃ a : ℕ, ∃ B : ℝ→ℝ, ∃ l r : ℝ, Even a ∧ M≤l ∧ l≤r ∧ r≤2*M ∧ r-l≤H ∧
      ContDiff ℝ (⊤ : ℕ∞) B ∧ (∀ x, x∉Icc l r → B x=0) ∧
      (∀ x, 0≤B x ∧ |B x|≤1 ∧ |deriv B x|≤1/H) ∧
      c*H/Real.log z < hexagonUnitBias (primorial ⌊z⌋₊) ⌊2*M⌋₊ a B := by
  obtain ⟨v,C,D,c,cp,dp,cpos,sm,cap,supp,good⟩ := hexagon_large_positive_row hu drop
  let K := 1+C^2+2*D*C
  have kp : 0<K := by dsimp [K]; positivity
  have kC : C^2≤K := by dsimp [K]; nlinarith [mul_pos dp cp]
  have kD : 2*D*C≤K := by dsimp [K]; nlinarith [sq_nonneg C]
  refine ⟨c/K,div_pos cpos kp,?_⟩
  filter_upwards [good,eventually_gt_atTop (2:ℝ)] with z data hz
  intro H M
  obtain ⟨a,ea,_,row⟩ := data
  let B := fun x : ℝ => (v (x/M)*v ((x-a)/H))/K
  let l := max M (a+H)
  let r := min (2*M) (a+2*H)
  have lg := Real.log_pos (show 1<z by linarith)
  have zp : 0<z := by linarith
  have hp : 0<H := Real.rpow_pos_of_pos zp _
  have mp : 0<M := Real.rpow_pos_of_pos zp _
  have hzM : M=H*z := Real.rpow_add_one zp.ne' _
  have hm : H≤M := by rw [hzM]; exact le_mul_of_one_le_right hp.le (by linarith)
  have cs : ContDiff ℝ (⊤ : ℕ∞) B := by dsimp [B]; fun_prop
  have vs (x : ℝ) (hx : x∉Icc l r) : B x=0 := by
    by_contra nz
    have p : v (x/M)≠0 := by intro h; simp [B,h] at nz
    have s : v ((x-a)/H)≠0 := by intro h; simp [B,h] at nz
    have p' : x/M∈Ioo (1:ℝ) 2 := Classical.byContradiction (fun h => p (supp _ h))
    have s' : (x-a)/H∈Ioo (1:ℝ) 2 := Classical.byContradiction (fun h => s (supp _ h))
    have xM := (lt_div_iff₀ mp).mp p'.1
    have xm := (div_lt_iff₀ mp).mp p'.2
    have xH := (lt_div_iff₀ hp).mp s'.1
    have xh := (div_lt_iff₀ hp).mp s'.2
    exact hx ⟨max_le (by linarith) (by linarith),le_min (by linarith) (by linarith)⟩
  have value (x : ℝ) : 0≤B x ∧ |B x|≤1 ∧ |deriv B x|≤1/H := by
    let y := x/M
    let t := (x-a)/H
    obtain ⟨yp,yb,dy⟩ := cap y
    obtain ⟨tp,tb,dt⟩ := cap t
    have l1 : HasDerivAt (fun w : ℝ => w/M) (1/M) x := (hasDerivAt_id x).div_const M
    have l2 : HasDerivAt (fun w : ℝ => (w-a)/H) (1/H) x := ((hasDerivAt_id x).sub_const (a:ℝ)).div_const H
    have dv := sm.differentiable (by simp)
    have id : deriv B x = ((deriv v y*(1/M))*v t + v y*(deriv v t*(1/H)))/K := by
      exact ((((dv y).hasDerivAt.comp x l1).mul ((dv t).hasDerivAt.comp x l2)).div_const K).deriv
    have pos : 0≤B x := div_nonneg (mul_nonneg yp tp) kp.le
    have cy : v y≤C := (le_abs_self _).trans yb
    have ct : v t≤C := (le_abs_self _).trans tb
    refine ⟨pos,?_,?_⟩
    · rw [abs_of_nonneg pos]
      exact (div_le_one kp).mpr ((mul_le_mul cy ct tp cp.le).trans (by nlinarith))
    · rw [id,abs_div,abs_of_pos kp]
      apply (div_le_iff₀ kp).mpr
      refine (abs_add_le ..).trans ?_
      simp only [abs_mul,abs_of_pos (one_div_pos.mpr mp),abs_of_pos (one_div_pos.mpr hp)]
      have q : 1/M≤1/H := one_div_le_one_div_of_le hp hm
      calc
        _ ≤ (D*(1/H))*C+C*(D*(1/H)) := by gcongr
        _ = (1/H)*(2*D*C) := by ring
        _ ≤ (1/H)*K := mul_le_mul_of_nonneg_left kD (one_div_pos.mpr hp).le
  have scaled : hexagonUnitBias (primorial ⌊z⌋₊) ⌊2*M⌋₊ a B =
      hexagonUnitBias (primorial ⌊z⌋₊) ⌊2*M⌋₊ a (fun x => v (x/M)*v ((x-a)/H))/K := by
    unfold hexagonUnitBias
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [B]; ring
  have lower : c/K*H/Real.log z < hexagonUnitBias (primorial ⌊z⌋₊) ⌊2*M⌋₊ a B := by
    rw [scaled,show c/K*H/Real.log z=(c*H/Real.log z)/K by ring]
    exact div_lt_div_of_pos_right row kp
  have lr : l≤r := by
    by_contra! no
    have zero (x : ℝ) : B x=0 := vs x (fun h => (not_le_of_gt no) (h.1.trans h.2))
    simp only [hexagonUnitBias,zero,mul_zero,zero_mul,Finset.sum_const_zero] at lower
    exact (not_lt_of_ge (by positivity : 0≤c/K*H/Real.log z)) lower
  refine ⟨a,B,l,r,ea,le_max_left ..,lr,min_le_left ..,?_,cs,vs,value,lower⟩
  have ll : (a:ℝ)+H≤l := le_max_right ..
  have rr : r≤(a:ℝ)+2*H := min_le_right ..
  linarith
end BandCollapse
