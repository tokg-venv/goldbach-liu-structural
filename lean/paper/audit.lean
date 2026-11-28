import Paper

/-! Kernel audit: print the axioms on which each headline theorem depends.
Expected output: the three standard axioms and nothing else.
Run with: lake env lean audit.lean -/

open BandCollapse

#print axioms plus_class_vanishes
#print axioms J_eq_zero
#print axioms Theta_ge_one
#print axioms Theta_half
#print axioms norm_ge_bilinear
#print axioms admissible_pair_iff
#print axioms admissible_pairs_eq_graph
#print axioms card_linear_regime
