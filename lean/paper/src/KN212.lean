import PNProdHol
import ZetaHol
import X1Hol
import Mathlib

/-!
# Proposition 4.4: K_N of formula (2.12) is holomorphic on the strip

Li--Liu's continuation gives

  K_N(s,z) = S(N) (pi/N)^(s+z) P_N(s+z) zeta(1-s-z) X_1(s) X_1(z),

and Proposition 4.4 states that this is holomorphic on 0 < Re s, Re z < 3/2.
Each factor is proved holomorphic in the tree: the exponential (PNProd), the Euler
product (PNProdHol), zeta (ZetaHol) and the Gamma ratio (X1Hol).

One honest restriction: PNprod_differentiableAt holds on Re w > 1, so the assembly
here needs Re(s+z) > 1 as well as the strip.  The paper's strip only gives
Re(s+z) > 0.  The Euler product does converge on Re w > 0 -- the bound |1+z| >= 2/3
used in the tree is what forced Re w > 1 -- so closing that gap is a refinement of
PNprod_differentiableAt, not a new idea. -/

open MeasureTheory

namespace BandCollapse

/-- **`K_N` in the form of formula (2.12).** -/
noncomputable def KN212 (N : ℕ) (S : ℂ) (s z : ℂ) : ℂ :=
  S * ((Real.pi : ℂ) / N) ^ (s + z) * PNprod N (s + z) *
    riemannZeta (1 - (s + z)) * X1 s * X1 z

/-- **`K_N` of (2.12) is holomorphic in `s` on the strip.** -/
theorem KN212_differentiableAt {N : ℕ} (hN : 0 < N) (S : ℂ) {s z : ℂ}
    (hs1 : 0 < s.re) (hs2 : s.re < 3 / 2) (hz1 : 0 < z.re) (hz2 : z.re < 3 / 2)
    (hsz : 1 < (s + z).re) :
    DifferentiableAt ℂ (fun w : ℂ => KN212 N S w z) s := by
  unfold KN212
  have hpi : DifferentiableAt ℂ (fun w : ℂ => ((Real.pi : ℂ) / N) ^ (w + z)) s :=
    cpow_pi_div_differentiableAt hN z s
  have hP : DifferentiableAt ℂ (fun w : ℂ => PNprod N (w + z)) s :=
    (PNprod_differentiableAt (N := N) (s := s + z) hsz).comp s
      (differentiableAt_id.add (differentiableAt_const (c := z)))
  have hz : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (1 - (w + z))) s :=
    zeta_one_sub_differentiableAt hs1 hz1
  have hX1 : DifferentiableAt ℂ (fun w : ℂ => X1 w * X1 z) s :=
    (X1_differentiableAt hs1 hs2).mul (differentiableAt_const (c := X1 z))
  simpa only [Pi.mul_apply, mul_assoc] using ((((hpi.mul hP).mul hz).mul hX1)).const_mul S

end BandCollapse