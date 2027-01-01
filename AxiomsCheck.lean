/-
  AxiomsCheck.lean
  Verify that every headline theorem depends ONLY on standard Lean 4 axioms
  (no `Lean.ofReduceBool`, no `Lean.trustCompiler`, no `sorryAx`).
-/

import SteinerTree

#print axioms SteinerTree.Rectilinear.l1TreeLen_eq_sum_axes
#print axioms SteinerTree.Rectilinear.d_dimensional_hanan_grid_theorem
#print axioms SteinerTree.Rectilinear.universal_metric_steiner_ratio_bound
#print axioms SteinerTree.Rectilinear.exact_cross_polytope_star_and_mst
#print axioms SteinerTree.Rectilinear.rectilinear_2d_diamond_ratio
#print axioms SteinerTree.Rectilinear.rectilinear_3d_octahedron_ratio

#print axioms SteinerTree.Euclidean3D.bc_norm_eq
#print axioms SteinerTree.Euclidean3D.bc_unit_edges
#print axioms SteinerTree.Euclidean3D.bc_dist_sq_ge_one
#print axioms SteinerTree.Euclidean3D.bc_steiner_geometry_exact
#print axioms SteinerTree.Euclidean3D.bc_asymptotic_ratio_bounds
#print axioms SteinerTree.Euclidean3D.regular_tetrahedron_ratio_bounds
#print axioms SteinerTree.Euclidean3D.boerdijk_coxeter_strictly_beats_tetrahedron
#print axioms SteinerTree.Euclidean3D.regular_tetrahedron_all_edges_equal
#print axioms SteinerTree.Euclidean3D.triangle_120_linear_bound_rat
#print axioms SteinerTree.Euclidean3D.euclidean_3d_n3_linear_combination
#print axioms SteinerTree.Euclidean3D.dihedral_twist_elimination
#print axioms SteinerTree.Euclidean3D.cross_edge_sos_case1
#print axioms SteinerTree.Euclidean3D.cross_edge_sos_case2

#print axioms SteinerTree.Grid.l1Dist_mod_two_eq_coordSum_diff
#print axioms SteinerTree.Grid.same_parity_distinct_l1Dist_ge_two
#print axioms SteinerTree.Grid.l1TreeLen_ge_length_and_deficit
#print axioms SteinerTree.Grid.universal_parity_degree_deficit
#print axioms SteinerTree.Grid.exact_tight_star_tree_theorem
#print axioms SteinerTree.Grid.grid_packing_upper_bound
#print axioms SteinerTree.Grid.grid_2x2_all_vertices_degree_two
#print axioms SteinerTree.Grid.staggered_comb_smin_bound

#print axioms SteinerTree.TightSpan.kuratowski_isometry
#print axioms SteinerTree.TightSpan.katetov_contraction
#print axioms SteinerTree.TightSpan.katetov_tree_contraction
#print axioms SteinerTree.TightSpan.three_point_half_perimeter_exact
#print axioms SteinerTree.TightSpan.four_point_tight_span_lower_bound
#print axioms SteinerTree.TightSpan.four_point_tight_span_exact_realization
#print axioms SteinerTree.TightSpan.gromov_hyperbolicity_steiner_ratio_surplus

#print axioms SteinerTree.BCR.collapse_preserves_bcr_feasible
#print axioms SteinerTree.BCR.terminal_bypass_preserves_bcr_feasible
#print axioms SteinerTree.BCR.steiner_matching_bcr_four_thirds
#print axioms SteinerTree.BCR.steiner_star_forest_bcr_bound
#print axioms SteinerTree.BCR.integral_matching_six_fifths
#print axioms SteinerTree.BCR.integral_star_forest_four_thirds
#print axioms SteinerTree.BCR.bcr_gap_corollaries_strictly_below_bgt
