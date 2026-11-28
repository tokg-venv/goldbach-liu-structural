import Paper
import Orthogonality
import LiLiu
import Collapse
import Identity
import Poisson

/-! Kernel audit: print the axioms on which each headline theorem depends.
Run with: lake env lean audit.lean -/

open BandCollapse

#print axioms plus_class_vanishes
#print axioms J_eq_zero
#print axioms Theta_ge_one
#print axioms Theta_half
#print axioms norm_ge_bilinear
#print axioms no_admissible_pair_of_two_mul_le
#print axioms admissible_pair_iff
#print axioms card_linear_regime
#print axioms IsR.toIsS
#print axioms two_div_sqrt_three_le_Theta
#print axioms one_sub_apply_neg_one
#print axioms one_sub_apply_neg_one_of_not_odd
#print axioms odd_orthogonality
#print axioms apply_neg_one_eq_one_or_neg_one
#print axioms even_or_odd_apply
#print axioms collapse_of_band_limit
#print axioms not_admissible_of_ne
#print axioms integral_poisson_zero
#print axioms integral_poisson_zero'
#print axioms one_div_two_mul_eq_poisson
