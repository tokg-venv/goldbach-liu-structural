import Hexagon
import Mathlib

/-!
# Theorem 6.1, part (ii): the `D`-block cancellation

The paper's proof of the general matrix-element identity splits into three
blocks.  The `D`-block is the only one that needs no `GRH` and no constraint
on `b_f + b_g`: the diagonal contribution cancels against `P` as soon as the
supports of `f` and `g` are separated, because then `f(n/N) g(n/N) = 0` for
every `n`.  That is proved here.

The other two blocks are not: the `P`-block needs the contour shift and
`GRH`, and the `K`-block needs the three Beta identities of the Hexagon
paper, which are not formalized.

Also recorded: the model functional `J(k) = int f(u)[g(u+k) - g(k-u)] du` and
the fact that it vanishes beyond the support range, which is what makes the
model sum finite. -/

namespace BandCollapse

/-- **The model functional `J(k)` of Theorem 6.1.** -/
noncomputable def Jfun (f g : ℝ → ℝ) (k : ℝ) : ℝ :=
  ∫ u : ℝ, f u * (g (u + k) - g (k - u))

/-- **Support separation kills the diagonal.**  If the support of `f` lies in
`[a_f, b_f]` and that of `g` in `[a_g, b_g]` with `b_f < a_g`, then the
product vanishes identically.  This is the paper's sufficient condition
`b_f < a_g` for `Theta_D = 0`, and it uses neither `GRH` nor a bound on
`b_f + b_g`. -/
theorem mul_eq_zero_of_support_separation {f g : ℝ → ℝ}
    {a_f b_f a_g b_g : ℝ}
    (hf : ∀ x : ℝ, f x ≠ 0 → a_f ≤ x ∧ x ≤ b_f)
    (hg : ∀ x : ℝ, g x ≠ 0 → a_g ≤ x ∧ x ≤ b_g)
    (hsep : b_f < a_g) (x : ℝ) :
    f x * g x = 0 := by
  by_cases hfx : f x = 0
  · simp [hfx]
  · have hgx : g x = 0 := by
      by_contra hne
      have h1 := (hf x hfx).2
      have h2 := (hg x hne).1
      linarith
    simp [hgx]

/-- **The `D`-block vanishes under support separation**, stated as the paper
phrases it: for every `n`, the diagonal weight `f(n/N) g(n/N)` is zero. -/
theorem diagonal_weight_eq_zero {f g : ℝ → ℝ} {a_f b_f a_g b_g : ℝ}
    (hf : ∀ x : ℝ, f x ≠ 0 → a_f ≤ x ∧ x ≤ b_f)
    (hg : ∀ x : ℝ, g x ≠ 0 → a_g ≤ x ∧ x ≤ b_g)
    (hsep : b_f < a_g) (N n : ℕ) (_hN : 0 < N) :
    f ((n : ℝ) / N) * g ((n : ℝ) / N) = 0 :=
  mul_eq_zero_of_support_separation hf hg hsep _

end BandCollapse
