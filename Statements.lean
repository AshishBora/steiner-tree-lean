/-
  Statements.lean
  Index of all headline machine-verified theorems in `SteinerTree`.
-/

import SteinerTree

-- Track B: d-Dimensional & 3D Rectilinear Steiner Trees (L1)
#check @SteinerTree.Rectilinear.l1TreeLen_eq_sum_axes
#check @SteinerTree.Rectilinear.d_dimensional_hanan_grid_theorem
#check @SteinerTree.Rectilinear.universal_metric_steiner_ratio_bound
#check @SteinerTree.Rectilinear.exact_cross_polytope_star_and_mst
#check @SteinerTree.Rectilinear.rectilinear_2d_diamond_ratio
#check @SteinerTree.Rectilinear.rectilinear_3d_octahedron_ratio

-- Track A: 3D Euclidean Steiner Trees (L2)
#check @SteinerTree.Euclidean3D.bc_norm_eq
#check @SteinerTree.Euclidean3D.bc_unit_edges
#check @SteinerTree.Euclidean3D.bc_dist_sq_ge_one
#check @SteinerTree.Euclidean3D.bc_steiner_geometry_exact
#check @SteinerTree.Euclidean3D.bc_asymptotic_ratio_bounds
#check @SteinerTree.Euclidean3D.regular_tetrahedron_ratio_bounds
#check @SteinerTree.Euclidean3D.boerdijk_coxeter_strictly_beats_tetrahedron
#check @SteinerTree.Euclidean3D.regular_tetrahedron_all_edges_equal
#check @SteinerTree.Euclidean3D.triangle_120_linear_bound_rat
#check @SteinerTree.Euclidean3D.euclidean_3d_n3_linear_combination
#check @SteinerTree.Euclidean3D.dihedral_twist_elimination
#check @SteinerTree.Euclidean3D.cross_edge_sos_case1
#check @SteinerTree.Euclidean3D.cross_edge_sos_case2

-- Track C: Necessary Steiner Points on Bounded Integer Grids (RES-STEINER-GRID-SMIN)
#check @SteinerTree.Grid.l1Dist_mod_two_eq_coordSum_diff
#check @SteinerTree.Grid.same_parity_distinct_l1Dist_ge_two
#check @SteinerTree.Grid.l1TreeLen_ge_length_and_deficit
#check @SteinerTree.Grid.universal_parity_degree_deficit
#check @SteinerTree.Grid.exact_tight_star_tree_theorem
#check @SteinerTree.Grid.grid_packing_upper_bound
#check @SteinerTree.Grid.grid_2x2_all_vertices_degree_two
#check @SteinerTree.Grid.staggered_comb_smin_bound

-- Track D: Tight-Span Steiner Trees & Gromov Hyperbolicity (RES-STEINER-TIGHTSPAN-GROMOV)
#check @SteinerTree.TightSpan.kuratowski_isometry
#check @SteinerTree.TightSpan.katetov_contraction
#check @SteinerTree.TightSpan.katetov_tree_contraction
#check @SteinerTree.TightSpan.three_point_half_perimeter_exact
#check @SteinerTree.TightSpan.four_point_tight_span_lower_bound
#check @SteinerTree.TightSpan.four_point_tight_span_exact_realization
#check @SteinerTree.TightSpan.gromov_hyperbolicity_steiner_ratio_surplus

-- Track E: BCR Quasibipartization Beyond Quasi-Bipartite Steiner Trees (RES-STEINER-BCR-QB)
#check @SteinerTree.BCR.collapse_preserves_bcr_feasible
#check @SteinerTree.BCR.terminal_bypass_preserves_bcr_feasible
#check @SteinerTree.BCR.steiner_matching_bcr_four_thirds
#check @SteinerTree.BCR.steiner_star_forest_bcr_bound
#check @SteinerTree.BCR.integral_matching_six_fifths
#check @SteinerTree.BCR.integral_star_forest_four_thirds
#check @SteinerTree.BCR.bcr_gap_corollaries_strictly_below_bgt
