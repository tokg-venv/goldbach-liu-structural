import HexagonMatrix

/-! # Extracting many biased moduli and prime pairs from a progression average -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace BandCollapse

/-- A positive excess in a progression sum forces many surviving moduli above
the threshold, even after deleting a specified finite exceptional set. -/
theorem hexagon_many_biased_moduli (targets exceptions : Finset ℕ) (B : ℝ → ℝ)
    {threshold cap : ℝ} (hcap : threshold < cap)
    (hpoint : ∀ N ∈ targets, hexagonBias N B ≤ cap) :
    ((∑ N ∈ targets, hexagonBias N B) - targets.card * threshold) / (cap-threshold)
      - exceptions.card ≤
      (((targets.filter (fun N => threshold < hexagonBias N B)) \ exceptions).card : ℝ) := by
  classical
  let good := targets.filter (fun N => threshold < hexagonBias N B)
  have sum :
      (∑ N ∈ targets, hexagonBias N B) ≤
        (targets.card : ℝ) * threshold + (good.card : ℝ) * (cap-threshold) := by
    calc
      _ ≤ ∑ N ∈ targets, (threshold + if threshold < hexagonBias N B then cap-threshold else 0) := by
        apply Finset.sum_le_sum
        intro N hN
        split_ifs with h
        · linarith [hpoint N hN]
        · simpa using le_of_not_gt h
      _ = _ := by simp [Finset.sum_add_distrib, ← Finset.sum_filter, good, mul_sub]
  have hg : ((∑ N ∈ targets, hexagonBias N B) - targets.card * threshold) / (cap-threshold) ≤ good.card :=
    (div_le_iff₀ (sub_pos.mpr hcap)).mpr (by linarith)
  have hremove : (good.card : ℝ) ≤ (good \ exceptions).card + (exceptions.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := good) (t := exceptions))
  change _ ≤ ((good \ exceptions).card : ℝ)
  linarith

/-- There are at most sqrt(U) log₂(U) proper prime powers up to U. -/
theorem hexagon_card_proper_prime_powers (U : ℕ) :
    ((Finset.Icc 1 U).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card ≤
      U.sqrt * Nat.log 2 U := by
  classical
  let bases := Finset.Icc 1 U.sqrt
  let exps := Finset.Icc 1 (Nat.log 2 U)
  have inc : (Finset.Icc 1 U).filter (fun m => IsPrimePow m ∧ ¬ m.Prime) ⊆
      (bases ×ˢ exps).image (fun pk : ℕ × ℕ => pk.1 ^ pk.2) := by
    intro m hm
    obtain ⟨hmU, hpow, hcom⟩ := Finset.mem_filter.mp hm
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff m).mp hpow
    obtain ⟨_, hU⟩ := Finset.mem_Icc.mp hmU
    have hk2 : 2 ≤ k := by
      by_contra! bad
      have h1 : k=1 := by omega
      exact hcom (by simpa [h1] using hp)
    have hp2 : p^2 ≤ U := (Nat.pow_le_pow_right hp.pos hk2).trans hU
    have h2k : 2^k ≤ U := (Nat.pow_le_pow_left hp.two_le _).trans hU
    apply Finset.mem_image.mpr
    refine ⟨(p,k), Finset.mem_product.mpr ⟨?_, ?_⟩,rfl⟩
    · exact Finset.mem_Icc.mpr ⟨hp.pos,Nat.le_sqrt.mpr (by simpa [pow_two] using hp2)⟩
    · exact Finset.mem_Icc.mpr ⟨hk,Nat.le_log_of_pow_le (by decide) h2k⟩
  exact (Finset.card_le_card inc).trans (Finset.card_image_le.trans (by simp [bases,exps]))

/-- Targets immediately above a proper prime power. Only the lower translate
N-m must be prime to count Goldbach representations. -/
def hexagonPowerExceptions (X U : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 (2*X)).filter (fun q => IsPrimePow q ∧ ¬ q.Prime)).biUnion
    (fun q => Finset.Icc (q+1) (q+U))

/-- An explicit bound for the possible losses from [X,2X]. -/
theorem hexagon_card_power_exceptions (X U : ℕ) :
    (hexagonPowerExceptions X U).card ≤ (2*X).sqrt * Nat.log 2 (2*X) * U := by
  classical
  let powers := (Finset.Icc 1 (2*X)).filter (fun q => IsPrimePow q ∧ ¬ q.Prime)
  calc
    _ ≤ ∑ q ∈ powers, (Finset.Icc (q+1) (q+U)).card := Finset.card_biUnion_le
    _ = powers.card * U := by simp [Nat.card_Icc]
    _ ≤ _ := Nat.mul_le_mul_right U (hexagon_card_proper_prime_powers (2*X))

/-- Outside the exceptional set, every prime power N-m with 1 ≤ m ≤ U is prime. -/
theorem hexagon_clear_left_of_not_exception {N X U : ℕ} (hn : N≤2*X) (cut : U<N)
    (h : N ∉ hexagonPowerExceptions X U) {m : ℕ} (hm : m ∈ Finset.Icc 1 U)
    (hp : IsPrimePow (N-m)) : (N-m).Prime := by
  classical
  by_contra nonprime
  apply h
  obtain ⟨mpos,mu⟩ := Finset.mem_Icc.mp hm
  apply Finset.mem_biUnion.mpr
  exact ⟨N-m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hp,nonprime⟩,
    Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩

/-- Ordered by their smaller prime, the pairs counted by Hexagon at N and U. -/
def hexagonSmallPrimes (N U : ℕ) : Finset ℕ :=
  (Finset.Icc 1 U).filter (fun p => p.Prime ∧ (N-p).Prime ∧ p < N-p)

/-- Bound the signed bias by the number of genuine prime pairs plus the cost
of proper prime powers on the small side. On the large side the excluded
neighborhood of prime powers is expressed only on the interval [N-U,N-1]. -/
theorem hexagon_bias_le_count (N U : ℕ) (hu : 0<U) (hsmall : 2 * U < N) (B : ℝ → ℝ)
    (hB : ∀ m : ℕ, 0 ≤ B m ∧ B m ≤ 1) (hs : ∀ m : ℕ, U < m → B m=0)
    (hclear : ∀ m ∈ Finset.Icc 1 U, IsPrimePow (N-m) → (N-m).Prime) :
    hexagonBias N B ≤
      ((hexagonSmallPrimes N U).card +
        (((Finset.Icc 1 U).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card : ℝ)) *
        (Real.log U * Real.log N) := by
  classical
  let S := (Finset.Icc 1 (N-1)).filter (fun m => Nat.Coprime m N)
  let P := hexagonSmallPrimes N U
  let E := (Finset.Icc 1 U).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)
  let C := Real.log U * Real.log N
  have z : 0 ≤ C := mul_nonneg
    (Real.log_nonneg (by exact_mod_cast hu)) (Real.log_nonneg (by exact_mod_cast (show 1≤N by omega)))
  let L := ArithmeticFunction.vonMangoldt
  have nonneg (m : ℕ) : 0 ≤ L m := ArithmeticFunction.vonMangoldt_nonneg
  have hsum : hexagonBias N B ≤ ∑ m ∈ S, if m ∈ P ∪ E then C else 0 := by
    apply Finset.sum_le_sum
    intro m hm
    obtain ⟨mpos, mlt⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hfloor : 0 ≤ (if m ∈ P ∪ E then C else 0) := by split_ifs <;> positivity
    by_cases mu : m≤U
    · by_cases hp : IsPrimePow m
      · by_cases hq : IsPrimePow (N-m)
        · have ib := Finset.mem_Icc.mpr ⟨mpos,mu⟩
          have mem : m ∈ P ∪ E := by
            by_cases prime : m.Prime
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ib,prime,hclear m ib hq,by omega⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ib,hp,prime⟩)
          rw [ite_eq_left mem]
          have hmL : L m ≤ Real.log U := ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast mpos) (by exact_mod_cast mu))
          have hnL : L (N-m) ≤ Real.log N := ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast (show 0<N-m by omega)) (by exact_mod_cast Nat.sub_le N m))
          change L m * B m * (L (N-m)-L (N+m)) ≤ C
          calc
            _ ≤ L m * B m * L (N-m) := by
              apply mul_le_mul_of_nonneg_left (sub_le_self _ (nonneg _)) (mul_nonneg (nonneg _) (hB m).1)
            _ ≤ L m * L (N-m) := by gcongr; exact mul_le_of_le_one_right (nonneg _) (hB m).2
            _ ≤ _ := mul_le_mul hmL hnL (nonneg _) (Real.log_nonneg (by exact_mod_cast hu))
        · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hq,zero_sub]
          exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (nonneg _) (hB m).1) (neg_nonpos.mpr (nonneg _))).trans hfloor
      · simpa [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp] using hfloor
    · simpa [hs m (lt_of_not_ge mu)] using hfloor
  have sub : S.filter (fun m => m ∈ P ∪ E) ⊆ P ∪ E := fun m hm => (Finset.mem_filter.mp hm).2
  have num := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  calc
    _ ≤ _ := hsum
    _ = ((S.filter (fun m => m ∈ P ∪ E)).card : ℝ)*C := by
      rw [← Finset.sum_filter]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast num) z

/-- Prime-pair lower bound at each surviving biased modulus, with an explicit
allowance for small proper prime powers. Each counted p satisfies p<N-p. -/
theorem hexagon_prime_pair_bound {N X U : ℕ} (hU : 1<U) (hsmall : 2*U<N) (hN : N≤2*X)
    (hgood : N ∉ hexagonPowerExceptions X U) (B : ℝ → ℝ)
    (hB : ∀ m : ℕ, 0 ≤ B m ∧ B m ≤ 1) (hs : ∀ m : ℕ, U < m → B m=0) :
    hexagonBias N B / (Real.log U * Real.log N) - (U.sqrt * Nat.log 2 U : ℕ) ≤
      ((hexagonSmallPrimes N U).card : ℝ) := by
  have Upos : 0 < U := by omega
  have hlog : 0 < Real.log U * Real.log N := mul_pos
    (Real.log_pos (by exact_mod_cast hU)) (Real.log_pos (by exact_mod_cast (show 1<N by omega)))
  have raw := hexagon_bias_le_count N U Upos hsmall B hB hs
    (fun _ hm => hexagon_clear_left_of_not_exception hN (by omega) hgood hm)
  have divbound := (div_le_iff₀ hlog).mpr raw
  have card : ((((Finset.Icc 1 U).filter (fun m => IsPrimePow m ∧ ¬m.Prime)).card : ℕ) : ℝ)
      ≤ ((U.sqrt * Nat.log 2 U : ℕ) : ℝ) := by exact_mod_cast hexagon_card_proper_prime_powers U
  linarith

end BandCollapse
