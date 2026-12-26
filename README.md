# Steiner Tree Theory in Lean 4 (Zero-Dependency)

Zero-dependency Lean 4 (`leanprover/lean4:v4.23.0`) verification of exact structural and ratio theorems for 3D & $d$-dimensional Rectilinear ($L_1$) and 3D Euclidean ($L_2$) Steiner Minimum Trees.

## Modules

### Track B — $d$-Dimensional & 3D Rectilinear Steiner Trees (`SteinerTree/Rectilinear/`)
- `Metric.lean`: Exact $L_1$ metric over $\mathbb{Z}^d$, triangle inequality, and coordinate-axis separability (`l1TreeLen_eq_sum_axes`).
- `HananGrid.lean`: **$d$-Dimensional Hanan Grid Theorem** (`d_dimensional_hanan_grid_theorem`) for all $d \ge 1$ and its **Box-Obstacle Extended Hanan Grid** generalization via the 1D affine-sliding coordinate-snap lemma.
- `MetricRatio.lean`: **Universal $n$-Terminal Metric Steiner Ratio Lower Bound** (`universal_metric_steiner_ratio_bound`, $n \cdot \text{MST} \le (2n-2)\cdot\text{SMT}$), **Exact $d$-Dimensional Rectilinear Steiner Ratio for all $2 \le n \le 2d$** (`exact_cross_polytope_star_and_mst`, $\rho_{d,n}(L_1) = \frac{n}{2n-2}$), with explicit corollaries for the 2D Diamond ($2/3$) and **3D Regular Octahedron ($3/5$)**.

### Track A — 3D Euclidean Steiner Trees (`SteinerTree/Euclidean3D/`)
- `BoerdijkCoxeter.lean`: Exact trigonometry-free rational recurrence ($c_k^2 + 5s_k^2 = 9^k$) for the **Boerdijk–Coxeter Tetrahedral 3-Sausage** (`bc_norm_eq`, `bc_unit_edges`, `bc_dist_sq_ge_one`), exact $120^\circ$ coaxial Steiner geometry (`bc_steiner_geometry_exact`), and exact rational enclosure of $\rho_{\mathrm{BC}}(\mathbb{R}^3) = \frac{3\sqrt{3}+\sqrt{7}}{10} \in (0.78418, 0.78420)$ (`bc_asymptotic_ratio_bounds`).
- `Platonic.lean`: Exact regular tetrahedron coordinates (`regular_tetrahedron_all_edges_equal`), ratio enclosure $\frac{1/\sqrt{2}+\sqrt{3}}{3} \in (0.81305, 0.81306)$ (`regular_tetrahedron_ratio_bounds`), and strict separation $\rho_{\mathrm{BC}} < \rho(\mathrm{Tet})$ (`boerdijk_coxeter_strictly_beats_tetrahedron`).
- `LowerBounds.lean`: Exact 3D $n=3$ rational linearization (`triangle_120_linear_bound_rat`, `euclidean_3d_n3_linear_combination`), 3D $n=4$ dihedral-twist elimination (`dihedral_twist_elimination`), and exact two-case Sum-of-Squares cross-edge identities (`cross_edge_sos_case1`, `cross_edge_sos_case2`).

## Verification

```bash
lake build
lake env lean Statements.lean
lake env lean AxiomsCheck.lean
```

Builds with **0 errors, 0 warnings, 0 `sorry`s**, and **standard axioms only** (`propext`, `Classical.choice`, `Quot.sound`).
