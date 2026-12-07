import HexagonDyadicCounting
import HexagonDyadicScale

/-! # Density supplied by a choice of residue classes in the Hexagon construction -/

set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped Topology
namespace BandCollapse

/-- A cover by residue classes bounds the number of candidate moduli before
any bias, prime-pair, or operator-norm condition is imposed. -/
theorem hexagon_card_of_row_cover {X q : ℕ} (A G : Finset ℕ)
    (cover : G ⊆ A.biUnion (hexagonDyadicClass X q)) :
    G.card ≤ A.card * (2*X/q+1) :=
  (Finset.card_le_card cover).trans (Finset.card_biUnion_le_card_mul _ _ _
    (fun a _ => hexagon_dyadic_card X q a))

private theorem twice_even_count_ge (X : ℕ) :
    X ≤ 2*((Icc X (2*X)).filter Even).card := by
  have h : (range (X/2+1)).card ≤ ((Icc X (2*X)).filter Even).card := by
    apply card_le_card_of_injOn (fun k => 2*(X-k))
    · intro k hk
      have hk' := mem_range.mp hk
      change 2*(X-k) ∈ (Icc X (2*X)).filter Even
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,⟨X-k,by omega⟩⟩
    · intro k hk l hl e
      have hk' := mem_range.mp hk
      have hl' := mem_range.mp hl
      change 2*(X-k)=2*(X-l) at e
      omega
  rw [card_range] at h
  omega

/-- Even relative to just the even integers, a vanishing proportion of
residue classes contributes a vanishing proportion of the dyadic block.
The moduli and selected classes may change with the block. -/
theorem hexagon_sparse_rows_density_zero {q : ℕ → ℕ} {A G : ℕ → Finset ℕ}
    (hq : ∀ᶠ X in atTop, 0 < q X ∧ q X ≤ X)
    (rows : Tendsto (fun X => ((A X).card : ℝ)/q X) atTop (𝓝 0))
    (cover : ∀ᶠ X in atTop, G X ⊆ (A X).biUnion (hexagonDyadicClass X (q X))) :
    Tendsto (fun X => ((G X).card : ℝ)/((Icc X (2*X)).filter Even).card) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ (by simpa using rows.const_mul 6)
  filter_upwards [hq,cover] with X hq hc
  let E := ((Icc X (2*X)).filter Even).card
  have qpos : (0:ℝ) < q X := by exact_mod_cast hq.1
  have qle : (q X:ℝ) ≤ X := by exact_mod_cast hq.2
  have xe : (X:ℝ) ≤ 2*(E:ℝ) := by exact_mod_cast twice_even_count_ge X
  have ep : (0:ℝ) < E := by linarith
  have raw := hexagon_card_of_row_cover (A X) (G X) hc
  have rn : (G X).card*(q X) ≤ (A X).card*(3*X) := by
    calc
      _ ≤ ((A X).card*(2*X/q X+1))*q X := Nat.mul_le_mul_right _ raw
      _ = (A X).card*((2*X/q X)*q X+q X) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by have := Nat.div_mul_le_self (2*X) (q X); omega)
  have rr : ((G X).card:ℝ)*(q X) ≤ ((A X).card:ℝ)*(3*X) := by exact_mod_cast rn
  change ((G X).card:ℝ)/E ≤ 6*(((A X).card:ℝ)/q X)
  rw [div_le_iff₀ ep]
  field_simp [qpos.ne']
  nlinarith only [rr,mul_le_mul_of_nonneg_left xe (Nat.cast_nonneg (A X).card : (0:ℝ) ≤ _)]

/-- In the full-primorial progression used by the verified Hexagon proof,
any one selected row has relative density zero among even moduli. -/
theorem hexagon_single_primorial_row_density_zero {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (a : ℕ → ℕ)
    (G : ℕ → Finset ℕ) (cover : ∀ᶠ X in atTop,
      G X ⊆ hexagonDyadicClass X (primorial ⌊(Real.log (X:ℝ))^d⌋₊) (a X)) :
    Tendsto (fun X => ((G X).card : ℝ)/((Icc X (2*X)).filter Even).card) atTop (𝓝 0) := by
  let z := fun X : ℕ => (Real.log (X:ℝ))^d
  let q := fun X : ℕ => primorial ⌊z X⌋₊
  have zg : Tendsto z atTop atTop := (tendsto_rpow_atTop hd).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have qg : Tendsto q atTop atTop := tendsto_atTop_mono (fun _ => le_primorial_self)
    (tendsto_nat_floor_atTop.comp zg)
  have inv : Tendsto (fun X => (1:ℝ)/(q X)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp qg)
  have small := hexagon_primorial_dyadic_power_scale hd hd1 (by norm_num : (0:ℝ)<1) 1 0 1 (by norm_num)
  apply hexagon_sparse_rows_density_zero (q:=q) (A:=fun X => {a X})
  · filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually small] with X hX
    refine ⟨primorial_pos _,?_⟩
    dsimp only [q,z]
    have h := hX
    simp at h
    exact_mod_cast h
  · simpa using inv
  · simpa using cover

/-- A subset of one selected primorial class cannot itself attain the
near-one relative density printed in the paper's Hexagon appendix. This
bound concerns precisely the single-class construction. -/
theorem hexagon_single_row_eventually_below_appendix_density {d ε : ℝ}
    (hd : 0 < d) (hd1 : d < 1) (ep : 0 < ε) (a : ℕ → ℕ) (G : ℕ → Finset ℕ)
    (cover : ∀ᶠ X in atTop, G X ⊆ hexagonDyadicClass X (primorial ⌊(Real.log (X:ℝ))^d⌋₊) (a X)) :
    ∀ᶠ X : ℕ in atTop, ((G X).card:ℝ)/((Icc X (2*X)).filter Even).card <
      1-Real.exp (-((Real.log (X:ℝ))^ε)) := by
  have rows := hexagon_single_primorial_row_density_zero hd hd1 a G cover
  have g := (tendsto_rpow_atTop ep).comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have small := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp g)
  filter_upwards [rows.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    small.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with X r s
  change Real.exp (-((Real.log (X:ℝ))^ε)) < 1/2 at s
  linarith

end BandCollapse
