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
