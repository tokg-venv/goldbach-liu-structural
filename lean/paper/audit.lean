import Paper

/-! Kernel audit: print the axioms on which each headline theorem depends.
Expected output: the three standard axioms and nothing else.
Run with: lake env lean audit.lean -/

open BandCollapse

#print axioms plus_class_vanishes
#print axioms J_eq_zero
#print axioms eta_mul_one_sub_le
#print axioms Theta_ge_one
#print axioms Theta_half
#print axioms norm_ge_bilinear
#print axioms plus_class_empty_of_lt
#print axioms minus_class_eq
#print axioms no_admissible_pair_of_two_mul_le
#print axioms admissible_pair_iff
#print axioms admissible_pairs_eq_graph
#print axioms card_linear_regime
#print axioms IsR.toIsS
#print axioms two_div_sqrt_three_le_Theta
