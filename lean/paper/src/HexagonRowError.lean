import HexagonWindowGrid
import HexagonMovingRow

/-! # Uniform approximation to the actual finite negative sieve row -/
set_option autoImplicit false
noncomputable section
open Set Finset
namespace BandCollapse

theorem hexagon_sqrt_log_le_row_power {b : ℝ} (hb : 1≤b) :
    Real.sqrt b*Real.log b ≤ 4*b^(63/64:ℝ) := by
  have bp : 0<b := by linarith
  have lg := Real.log_le_rpow_div bp.le (by norm_num : (0:ℝ)<1/4)
  rw [Real.sqrt_eq_rpow]
  calc
    _ ≤ b^(1/2:ℝ)*(b^(1/4:ℝ)/(1/4)) := mul_le_mul_of_nonneg_left lg (by positivity)
    _ = 4*b^(3/4:ℝ) := by
      rw [show (3/4:ℝ)=1/2+1/4 by norm_num,Real.rpow_add bp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb (by norm_num)) (by norm_num)

/-- The finite inner sum indexed by t=a+m equals its uniform main term
up to O(H²/M + M^(63/64)). The bound includes the endpoints of the support. -/
theorem hexagon_negative_row_error (w v : ℝ→ℝ) (hv : ContDiff ℝ 1 v)
    (ws : ∀ x, 2<x → w x=0) (vs : ∀ x, x∉Ioo (1:ℝ) 2 → v x=0)
    (vmass : ∫ y in (1:ℝ)..2, v y=1)
    {W D : ℝ} (wp : 0<W) (dp : 0<D) (cap : ∀ x, |w x|≤W) (lip : ∀ x y, |w x-w y| ≤ D*|x-y|) :
    ∃ C H₀ : ℝ, 0<C ∧ 0<H₀ ∧ ∀ H M : ℝ, H₀≤H → H≤M → ∀ t : ℕ, (t:ℝ)≤4*M →
    |(∑ n ∈ (Finset.Icc 1 ⌊2*M⌋₊).filter Odd, ConditionalGoldbach.mangoldt n*
        w (n/M)*v (((2*n-t:ℕ):ℝ)/H)) - H/2*w (t/(2*M))| ≤
      C*(H^2/M+M^(63/64:ℝ)) := by
  obtain ⟨K,x₀,kp,xp,bd⟩ := hexagon_weighted_odd_prime_row w v hv
    (vs 1 (by simp)) (vs 2 (by simp)) vmass wp dp cap lip
  refine ⟨K*20,max 2 (2*x₀),by positivity,lt_of_lt_of_le (by norm_num) (le_max_left ..),?_⟩
  intro H M hH hM t ht
  have h2 := (le_max_left 2 (2*x₀)).trans hH
  have hX := (le_max_right 2 (2*x₀)).trans hH
  have hp : 0<H := by linarith
  have mp := hp.trans_le hM
  let a := ((t:ℝ)+H)/2
  let b := ((t:ℝ)+2*H)/2
  have len : b-a=H/2 := by dsimp [a,b]; ring
  have ba : a<b := by dsimp [a,b]; linarith
  have non := Nat.cast_nonneg (α:=ℝ) t
  have b1 : 1≤b := by dsimp [b]; linarith
  have b4 : b≤4*M := by dsimp [b]; linarith
  have pow : b^(63/64:ℝ) ≤ 4*M^(63/64:ℝ) := by
    calc
      _ ≤ (4*M)^(63/64:ℝ) := Real.rpow_le_rpow (by linarith) b4 (by norm_num)
      _ = (4:ℝ)^(63/64:ℝ)*M^(63/64:ℝ) := Real.mul_rpow (by norm_num) mp.le
      _ ≤ _ := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) (by norm_num : (63/64:ℝ)≤1)
        rw [Real.rpow_one] at h
        gcongr
  have h := bd a b M (by dsimp [a]; linarith) ba (by rw [len]; linarith)
  have eq : (2*a-b)/M=(t:ℝ)/(2*M) := by dsimp [a,b]; ring
  rw [len,eq] at h
  rw [hexagon_grid_to_moving_interval mp hp w v ws vs t]
  have len' : ((t:ℝ)+2*H)/2-((t:ℝ)+H)/2=H/2 := len
  rw [len']
  refine h.trans ?_
  have sq : (H/2)^2/M ≤ H^2/M := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg H]) mp.le
  have root := (hexagon_sqrt_log_le_row_power b1).trans (mul_le_mul_of_nonneg_left pow (by norm_num))
  have Hpos : 0≤H^2/M := by positivity
  calc
    _ ≤ K*(H^2/M+4*M^(63/64:ℝ)+4*(4*M^(63/64:ℝ))) := by gcongr
    _ ≤ (K*20)*(H^2/M+M^(63/64:ℝ)) := by nlinarith [mul_nonneg kp.le Hpos]
end BandCollapse
