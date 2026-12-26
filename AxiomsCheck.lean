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
