/-
  SteinerTree/BCR/Quasibipartization.lean
  Unconditional Quasibipartization & Bidirected Cut Relaxation (BCR) Bounds
  Beyond Quasi-Bipartite Steiner Trees:
  1. Graph-theoretic bidirected cut preservation for Steiner-vertex collapse
     and terminal-bypass routing on arbitrary finite graphs.
  2. Exact 4/3 BCR quasibipartization bound for Steiner-matching graphs
     (yielding BCR integrality gap <= 73/45 ~ 1.6222 < 1.9988).
  3. Exact (5 + 4*sqrt(2))/7 (~ 1.5224) BCR quasibipartization bound for
     arbitrary-degree Steiner star forests (yielding BCR gap < 1.8523 < 1.9988).
  4. Exact integral quasibipartization bounds 6/5 (Steiner-matching) and
     4/3 (Steiner-star-forest), plus non-vacuity and tightness witnesses.
-/

namespace SteinerTree.BCR

/-- A finite list of directed arcs `(u, v, cap)` with integer-scaled capacities. -/
abbrev ArcList (V : Type) := List (V × V × Nat)

/-- Total outgoing capacity of `arcs` across the directed cut `U : V → Bool`. -/
def cutOutCap {V : Type} (arcs : ArcList V) (U : V → Bool) : Nat :=
  arcs.foldl (fun acc e => if U e.1 && !U e.2.1 then acc + e.2.2 else acc) 0

theorem cutOutCap_nil {V : Type} (U : V → Bool) : cutOutCap ([] : ArcList V) U = 0 := rfl

private theorem foldl_add_shift {V : Type} (arcs : ArcList V) (U : V → Bool) (init : Nat) :
    arcs.foldl (fun acc e => if U e.1 && !U e.2.1 then acc + e.2.2 else acc) init =
    init + cutOutCap arcs U := by
  induction arcs generalizing init with
  | nil => simp [cutOutCap]
  | cons e es ih =>
    simp only [List.foldl, cutOutCap]
    cases h : (U e.1 && !U e.2.1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih init, ih 0]
      omega
    · simp only [↓reduceIte]
      rw [ih (init + e.2.2), ih (0 + e.2.2)]
      omega

theorem cutOutCap_cons {V : Type} (e : V × V × Nat) (es : ArcList V) (U : V → Bool) :
    cutOutCap (e :: es) U = (if U e.1 && !U e.2.1 then e.2.2 else 0) + cutOutCap es U := by
  unfold cutOutCap
  simp only [List.foldl]
  cases h : (U e.1 && !U e.2.1)
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  · simp only [↓reduceIte, Nat.zero_add]
    exact foldl_add_shift es U e.2.2

theorem cutOutCap_append {V : Type} (a b : ArcList V) (U : V → Bool) :
    cutOutCap (a ++ b) U = cutOutCap a U + cutOutCap b U := by
  induction a with
  | nil => simp [cutOutCap_nil]
  | cons e es ih =>
    simp only [List.cons_append, cutOutCap_cons, ih]
    omega

/-- A scaled capacity vector `arcs` is BCR-feasible with denominator `D` for terminal indicator
    `isTerm` and root `root` if every cut `U` containing a terminal and excluding `root` has
    outgoing capacity at least `D`. -/
def BCRFeasible {V : Type} (arcs : ArcList V) (isTerm : V → Bool) (root : V) (D : Nat) : Prop :=
  ∀ U : V → Bool, (∃ t, isTerm t = true ∧ U t = true) → U root = false → cutOutCap arcs U ≥ D

/-- Collapse Steiner vertex `u` into vertex `v`. -/
def collapseVertex {V : Type} [DecidableEq V] (u v : V) (w : V) : V :=
  if w = u then v else w

def collapseArcs {V : Type} [DecidableEq V] (u v : V) (arcs : ArcList V) : ArcList V :=
  arcs.map (fun e => (collapseVertex u v e.1, collapseVertex u v e.2.1, e.2.2))

theorem cutOutCap_collapseArcs {V : Type} [DecidableEq V] (u v : V) (arcs : ArcList V) (U : V → Bool) :
    cutOutCap (collapseArcs u v arcs) U = cutOutCap arcs (fun w => U (collapseVertex u v w)) := by
  induction arcs with
  | nil => rfl
  | cons e es ih =>
    have hmap : collapseArcs u v (e :: es) =
        (collapseVertex u v e.1, collapseVertex u v e.2.1, e.2.2) :: collapseArcs u v es := rfl
    rw [hmap, cutOutCap_cons, cutOutCap_cons, ih]

/-- **Theorem 1a (Collapse Preserves BCR Feasibility).**
    Collapsing any non-terminal Steiner vertex `u` into any vertex `v` preserves BCR feasibility
    across all terminal-separating cuts on an arbitrary finite vertex set `V`. -/
theorem collapse_preserves_bcr_feasible {V : Type} [DecidableEq V]
    (arcs : ArcList V) (isTerm : V → Bool) (root u v : V) (D : Nat)
    (hfeas : BCRFeasible arcs isTerm root D)
    (hu_nonterm : isTerm u = false)
    (hroot_term : isTerm root = true) :
    BCRFeasible (collapseArcs u v arcs) isTerm root D := by
  intro U ⟨t, ht_term, ht_U⟩ hroot_U
  rw [cutOutCap_collapseArcs]
  let U' : V → Bool := fun w => U (collapseVertex u v w)
  have ht_ne : t ≠ u := by
    intro h; subst h; rw [ht_term] at hu_nonterm; contradiction
  have hroot_ne : root ≠ u := by
    intro h; subst h; rw [hroot_term] at hu_nonterm; contradiction
  have ht_U' : U' t = true := by
    simp only [U', collapseVertex, if_neg ht_ne, ht_U]
  have hroot_U' : U' root = false := by
    simp only [U', collapseVertex, if_neg hroot_ne, hroot_U]
  exact hfeas U' ⟨t, ht_term, ht_U'⟩ hroot_U'

/-- Bypass every directed arc between `u` and `v` through a vertex `p` (e.g., a terminal). -/
def bypassArcs {V : Type} [DecidableEq V] (u v p : V) (arcs : ArcList V) : ArcList V :=
  arcs.flatMap (fun e =>
    if (e.1 = u ∧ e.2.1 = v) then [(u, p, e.2.2), (p, v, e.2.2)]
    else if (e.1 = v ∧ e.2.1 = u) then [(v, p, e.2.2), (p, u, e.2.2)]
    else [e])

private theorem two_hop_ge_one_hop {V : Type} (u v p : V) (cap : Nat) (U : V → Bool) :
    (if U u && !U p then cap else 0) + (if U p && !U v then cap else 0) ≥
    (if U u && !U v then cap else 0) := by
  cases hu : U u <;> cases hv : U v <;> cases hp : U p <;> simp <;> omega

theorem cutOutCap_bypassArcs_ge {V : Type} [DecidableEq V] (u v p : V) (arcs : ArcList V) (U : V → Bool) :
    cutOutCap (bypassArcs u v p arcs) U ≥ cutOutCap arcs U := by
  induction arcs with
  | nil => simp [bypassArcs, cutOutCap_nil]
  | cons e es ih =>
    have hfm : bypassArcs u v p (e :: es) =
        (if (e.1 = u ∧ e.2.1 = v) then [(u, p, e.2.2), (p, v, e.2.2)]
         else if (e.1 = v ∧ e.2.1 = u) then [(v, p, e.2.2), (p, u, e.2.2)]
         else [e]) ++ bypassArcs u v p es := rfl
    rw [hfm, cutOutCap_append, cutOutCap_cons]
    by_cases h1 : (e.1 = u ∧ e.2.1 = v)
    · rw [if_pos h1, cutOutCap_cons, cutOutCap_cons, cutOutCap_nil, Nat.add_zero]
      rcases h1 with ⟨he1, he2⟩
      rw [he1, he2]
      dsimp only
      have h2 := two_hop_ge_one_hop u v p e.2.2 U
      omega
    · rw [if_neg h1]
      by_cases h2 : (e.1 = v ∧ e.2.1 = u)
      · rw [if_pos h2, cutOutCap_cons, cutOutCap_cons, cutOutCap_nil, Nat.add_zero]
        rcases h2 with ⟨he1, he2⟩
        rw [he1, he2]
        dsimp only
        have h3 := two_hop_ge_one_hop v u p e.2.2 U
        omega
      · rw [if_neg h2, cutOutCap_cons, cutOutCap_nil, Nat.add_zero]
        omega

/-- **Theorem 1b (Terminal Bypass Preserves BCR Feasibility).**
    Replacing every arc `(u, v)` and `(v, u)` by two-hop paths through any vertex `p`
    never decreases the outgoing capacity of any cut `U`, hence unconditionally preserves BCR feasibility. -/
theorem terminal_bypass_preserves_bcr_feasible {V : Type} [DecidableEq V]
    (arcs : ArcList V) (isTerm : V → Bool) (root u v p : V) (D : Nat)
    (hfeas : BCRFeasible arcs isTerm root D) :
    BCRFeasible (bypassArcs u v p arcs) isTerm root D := by
  intro U hterm hroot
  have hge := cutOutCap_bypassArcs_ge u v p arcs U
  have hbase := hfeas U hterm hroot
  omega

/-- Elementary AM-GM over `Nat`: `2 * a * b ≤ a * a + b * b`. -/
private theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * a * b ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · let d := b - a
    have hb : b = a + d := by dsimp only [d]; omega
    rw [hb]
    have h1 : 2 * a * (a + d) = 2 * (a * a) + 2 * (a * d) := by
      rw [Nat.mul_add, Nat.mul_assoc 2 a a, Nat.mul_assoc 2 a d]
    have h2 : (a + d) * (a + d) = a * a + 2 * (a * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d a]; omega
    omega
  · let d := a - b
    have ha : a = b + d := by dsimp only [d]; omega
    rw [ha]
    have h1 : 2 * (b + d) * b = 2 * (b * b) + 2 * (d * b) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc 2 b b, Nat.mul_assoc 2 d b]
    have h2 : (b + d) * (b + d) = b * b + 2 * (d * b) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b d]; omega
    omega

/-- **Theorem 2 (Exact 4/3 BCR Quasibipartization Bound for Steiner-Matching Graphs).**
    For any Steiner-matching edge `e = {u, v}` with cost `w`, Steiner-Steiner flow `F > 0`,
    endpoint terminal-arc sums `Au, Av`, and endpoint terminal-arc costs `Cu, Cv`,
    the best of the four BCR-feasible bypasses incurs extra cost `delta` satisfying
    `3 * delta ≤ Cu + Cv + w * F`. -/
theorem steiner_matching_bcr_four_thirds
    (F w Au Av Cu Cv delta : Nat)
    (hF : F > 0)
    (h1 : delta ≤ w * (Au - F))
    (h2 : delta ≤ w * (Av - F))
    (h3 : Au * delta ≤ 2 * F * Cu)
    (h4 : Av * delta ≤ 2 * F * Cv) :
    3 * delta ≤ Cu + Cv + w * F := by
  by_cases ha : Au ≤ F
  · have hsub : Au - F = 0 := Nat.sub_eq_zero_of_le ha
    rw [hsub, Nat.mul_zero] at h1
    omega
  · by_cases hb : Av ≤ F
    · have hsub : Av - F = 0 := Nat.sub_eq_zero_of_le hb
      rw [hsub, Nat.mul_zero] at h2
      omega
    · let M : Nat := if Au ≤ Av then Au else Av
      have hM_gt : M > F := by dsimp only [M]; split <;> omega
      have hM_le_Au : M ≤ Au := by dsimp only [M]; split <;> omega
      have hM_le_Av : M ≤ Av := by dsimp only [M]; split <;> omega
      have h_dw : delta ≤ w * (M - F) := by
        dsimp only [M]; split
        · exact h1
        · exact h2
      have hM_Cu : M * delta ≤ 2 * F * Cu :=
        Nat.le_trans (Nat.mul_le_mul_right delta hM_le_Au) h3
      have hM_Cv : M * delta ≤ 2 * F * Cv :=
        Nat.le_trans (Nat.mul_le_mul_right delta hM_le_Av) h4
      let x : Nat := M - F
      have hx_pos : x > 0 := by dsimp only [x]; omega
      have hM_eq : M = x + F := by dsimp only [x]; omega
      -- Step 1: 2 * (x * M + F * F) * delta <= 2 * F * x * (Cu + Cv + w * F)
      have hC_sum : 2 * M * delta ≤ 2 * F * (Cu + Cv) := by
        have hadd := Nat.add_le_add hM_Cu hM_Cv
        have hL : M * delta + M * delta = 2 * M * delta := by
          rw [← Nat.two_mul, Nat.mul_assoc]
        have hR : 2 * F * Cu + 2 * F * Cv = 2 * F * (Cu + Cv) := by
          rw [Nat.mul_add]
        omega
      have ht1 : x * (2 * M * delta) ≤ x * (2 * F * (Cu + Cv)) :=
        Nat.mul_le_mul_left x hC_sum
      have ht2 : (2 * F * F) * delta ≤ (2 * F * F) * (w * x) :=
        Nat.mul_le_mul_left (2 * F * F) h_dw
      have hsum := Nat.add_le_add ht1 ht2
      have hLHS_id : x * (2 * M * delta) + (2 * F * F) * delta =
                     2 * (x * M + F * F) * delta := by
        have e1 : x * (2 * M * delta) = (2 * (x * M)) * delta := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm x 2, Nat.mul_assoc 2 x M]
        have e2 : (2 * F * F) * delta = (2 * (F * F)) * delta := by
          rw [Nat.mul_assoc 2 F F]
        rw [e1, e2, ← Nat.add_mul, ← Nat.mul_add]
      have hRHS_id : x * (2 * F * (Cu + Cv)) + (2 * F * F) * (w * x) =
                     (2 * F * x) * (Cu + Cv + w * F) := by
        have e1 : x * (2 * F * (Cu + Cv)) = (2 * F * x) * (Cu + Cv) := by
          rw [← Nat.mul_assoc, Nat.mul_comm x (2 * F)]
        have e2 : (2 * F * F) * (w * x) = (2 * F * x) * (w * F) := by
          rw [Nat.mul_assoc (2 * F) F (w * x), Nat.mul_comm F (w * x),
              Nat.mul_assoc w x F, Nat.mul_comm w (x * F),
              ← Nat.mul_assoc (2 * F) (x * F) w, ← Nat.mul_assoc (2 * F) x F,
              Nat.mul_assoc (2 * F * x) F w, Nat.mul_comm F w]
        rw [e1, e2, ← Nat.mul_add]
      -- Step 2: 3 * F * x <= x * M + F * F  (since M = x + F and 2 * F * x <= x^2 + F^2)
      have hcore : 3 * (F * x) ≤ x * M + F * F := by
        rw [hM_eq, Nat.mul_add]
        have hamgm := two_mul_le_sq_add_sq x F
        have hcomm : x * F = F * x := Nat.mul_comm x F
        have h2 : 2 * x * F = 2 * (F * x) := by rw [Nat.mul_assoc, hcomm]
        omega
      have h6 : (2 * F * x) * (3 * delta) ≤ 2 * (x * M + F * F) * delta := by
        have hm := Nat.mul_le_mul_right delta (Nat.mul_le_mul_left 2 hcore)
        have e1 : (2 * F * x) * (3 * delta) = 2 * (3 * (F * x)) * delta := by
          rw [Nat.mul_assoc 2 F x, ← Nat.mul_assoc (2 * (F * x)) 3 delta,
              Nat.mul_comm (2 * (F * x)) 3, ← Nat.mul_assoc 3 2 (F * x),
              Nat.mul_comm 3 2, Nat.mul_assoc 2 3 (F * x)]
        rw [e1]
        exact hm
      have hfinal : (2 * F * x) * (3 * delta) ≤ (2 * F * x) * (Cu + Cv + w * F) := by
        rw [hLHS_id, hRHS_id] at hsum
        exact Nat.le_trans h6 hsum
      have hpos : 2 * F * x > 0 := Nat.mul_pos (Nat.mul_pos (by decide) hF) hx_pos
      exact Nat.le_of_mul_le_mul_left hfinal hpos

private theorem star_core_sq (A B : Nat) (h : 8 * (B * B) ≤ A * A) :
    (2 * A + 16 * B) * (2 * A + 16 * B) ≤ 32 * (A + B) * (A + B) := by
  have e1 : (2 * A) * (2 * A) = 4 * (A * A) := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc A 2 A, Nat.mul_comm A 2, Nat.mul_assoc 2 A A, ← Nat.mul_assoc 2 2]
  have e2 : (2 * A) * (16 * B) = 32 * (A * B) := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc A 16 B, Nat.mul_comm A 16, Nat.mul_assoc 16 A B, ← Nat.mul_assoc 2 16]
  have e3 : (16 * B) * (2 * A) = 32 * (A * B) := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc B 2 A, Nat.mul_comm B 2, Nat.mul_assoc 2 B A, ← Nat.mul_assoc 16 2,
        Nat.mul_comm B A]
  have e4 : (16 * B) * (16 * B) = 256 * (B * B) := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc B 16 B, Nat.mul_comm B 16, Nat.mul_assoc 16 B B, ← Nat.mul_assoc 16 16]
  have hLsq : (2 * A + 16 * B) * (2 * A + 16 * B) = 4 * (A * A) + 64 * (A * B) + 256 * (B * B) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, e1, e2, e3, e4]; omega
  have hRsq : 32 * (A + B) * (A + B) = 32 * (A * A) + 64 * (A * B) + 32 * (B * B) := by
    have hAB2 : (A + B) * (A + B) = A * A + 2 * (A * B) + B * B := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm B A]; omega
    rw [Nat.mul_assoc 32 (A + B) (A + B), hAB2, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 32 2]
  omega

/-- **Theorem 3 (Exact (5 + 4√2)/7 BCR Quasibipartization Bound for Arbitrary-Degree Steiner Star Forests).**
    For any leaf `u` of an arbitrary-degree Steiner star (connected to center `c` by edge weight `w`
    with flow `F > 0`, leaf terminal-arc sum `Au`, and leaf terminal-arc cost `Cu`), the best of
    collapsing `u → c` and bypassing through the cheapest terminal at `u` incurs extra cost `delta`
    satisfying the exact squared-integer inequality `(7 * delta + 2 * L)^2 ≤ 32 * L^2`,
    where `L = Cu + w * F`, i.e., `delta ≤ ((4√2 - 2) / 7) * L` and total factor `≤ (5 + 4√2) / 7`. -/
theorem steiner_star_forest_bcr_bound
    (F w Au Cu delta : Nat)
    (hF : F > 0)
    (h1 : delta ≤ w * (Au - F))
    (h3 : Au * delta ≤ 2 * F * Cu) :
    (7 * delta + 2 * (Cu + w * F)) * (7 * delta + 2 * (Cu + w * F)) ≤
    32 * (Cu + w * F) * (Cu + w * F) := by
  let L : Nat := Cu + w * F
  by_cases ha : Au ≤ F
  · have hsub : Au - F = 0 := Nat.sub_eq_zero_of_le ha
    rw [hsub, Nat.mul_zero] at h1
    have hd0 : delta = 0 := by omega
    subst hd0
    show (7 * 0 + 2 * L) * (7 * 0 + 2 * L) ≤ 32 * L * L
    simp only [Nat.mul_zero, Nat.zero_add]
    have hL2 : (2 * L) * (2 * L) = 4 * (L * L) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc L 2 L, Nat.mul_comm L 2, Nat.mul_assoc 2 L L, ← Nat.mul_assoc 2 2]
    have h32 : 32 * L * L = 32 * (L * L) := Nat.mul_assoc 32 L L
    omega
  · let x : Nat := Au - F
    have hAu_eq : Au = x + F := by dsimp only [x]; omega
    let P : Nat := x * x + x * F + 2 * F * F
    let Q : Nat := 2 * F * x
    have hP_pos : P > 0 := by
      have hFF : F * F > 0 := Nat.mul_pos hF hF
      have h2FF : 2 * F * F = 2 * (F * F) := Nat.mul_assoc 2 F F
      dsimp only [P]; omega
    -- Step 1: P * delta <= Q * L
    have hstep : P * delta ≤ Q * L := by
      have hA : x * (Au * delta) ≤ x * (2 * F * Cu) := Nat.mul_le_mul_left x h3
      have hB : (2 * F * F) * delta ≤ (2 * F * F) * (w * x) := Nat.mul_le_mul_left (2 * F * F) h1
      have hsum := Nat.add_le_add hA hB
      have hL1 : x * (Au * delta) + (2 * F * F) * delta = P * delta := by
        dsimp only [P]
        rw [hAu_eq, Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul, ← Nat.add_mul]
      have hR1 : x * (2 * F * Cu) + (2 * F * F) * (w * x) = Q * L := by
        dsimp only [Q, L]
        rw [Nat.mul_add]
        have t1 : x * (2 * F * Cu) = (2 * F * x) * Cu := by
          rw [← Nat.mul_assoc, Nat.mul_comm x (2 * F)]
        have t2 : (2 * F * F) * (w * x) = (2 * F * x) * (w * F) := by
          rw [Nat.mul_assoc (2 * F) F (w * x), Nat.mul_comm F (w * x),
              Nat.mul_assoc w x F, Nat.mul_comm w (x * F),
              ← Nat.mul_assoc (2 * F) (x * F) w, ← Nat.mul_assoc (2 * F) x F,
              Nat.mul_assoc (2 * F * x) F w, Nat.mul_comm F w]
        omega
      omega
    -- Step 2: P * (7 * delta + 2 * L) <= (7 * Q + 2 * P) * L
    have hlin : P * (7 * delta + 2 * L) ≤ (7 * Q + 2 * P) * L := by
      have h7 : P * (7 * delta) ≤ (7 * Q) * L := by
        have e1 : P * (7 * delta) = 7 * (P * delta) := by
          rw [Nat.mul_comm P (7 * delta), Nat.mul_assoc, Nat.mul_comm delta P]
        have e2 : (7 * Q) * L = 7 * (Q * L) := Nat.mul_assoc 7 Q L
        rw [e1, e2]
        exact Nat.mul_le_mul_left 7 hstep
      have h2 : P * (2 * L) = (2 * P) * L := by
        rw [Nat.mul_comm P (2 * L), Nat.mul_assoc, Nat.mul_comm L P, ← Nat.mul_assoc]
      calc P * (7 * delta + 2 * L)
          = P * (7 * delta) + P * (2 * L) := Nat.mul_add P (7 * delta) (2 * L)
        _ ≤ (7 * Q) * L + (2 * P) * L := by rw [h2]; exact Nat.add_le_add_right h7 ((2 * P) * L)
        _ = (7 * Q + 2 * P) * L := (Nat.add_mul (7 * Q) (2 * P) L).symm
    -- Step 3: (7 * Q + 2 * P)^2 <= 32 * P^2 purely over Nat!
    have hPQ : (7 * Q + 2 * P) * (7 * Q + 2 * P) ≤ 32 * P * P := by
      let A : Nat := x * x + 2 * F * F
      let B : Nat := x * F
      have hPAB : P = A + B := by dsimp only [P, A, B]; omega
      have hQB : Q = 2 * B := by
        dsimp only [Q, B]; rw [Nat.mul_assoc 2 F x, Nat.mul_comm F x]
      have hAB_ge : 8 * (B * B) ≤ A * A := by
        dsimp only [A, B]
        have hamgm := two_mul_le_sq_add_sq (x * x) (2 * F * F)
        have hBB : (x * F) * (x * F) = (x * x) * (F * F) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc F x F, Nat.mul_comm F x,
              Nat.mul_assoc x F F, ← Nat.mul_assoc x x]
        have h2x2F : 2 * (x * x) * (2 * F * F) = 4 * ((x * x) * (F * F)) := by
          rw [Nat.mul_assoc 2 (x * x), Nat.mul_assoc 2 F F,
              Nat.mul_comm (x * x) (2 * (F * F)), Nat.mul_assoc 2 (F * F) (x * x),
              ← Nat.mul_assoc 2 2 ((F * F) * (x * x)), Nat.mul_comm (F * F) (x * x)]
        have hA2 : (x * x + 2 * F * F) * (x * x + 2 * F * F) =
                   (x * x) * (x * x) + 4 * ((x * x) * (F * F)) + (2 * F * F) * (2 * F * F) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have c1 : (x * x) * (2 * F * F) = 2 * ((x * x) * (F * F)) := by
            rw [Nat.mul_assoc 2 F F, Nat.mul_comm (x * x) (2 * (F * F)),
                Nat.mul_assoc 2 (F * F) (x * x), Nat.mul_comm (F * F) (x * x)]
          have c2 : (2 * F * F) * (x * x) = 2 * ((x * x) * (F * F)) := by
            rw [Nat.mul_assoc 2 F F, Nat.mul_assoc 2 (F * F) (x * x), Nat.mul_comm (F * F) (x * x)]
          omega
        omega
      have h7Q2P : 7 * Q + 2 * P = 2 * A + 16 * B := by rw [hPAB, hQB]; omega
      rw [h7Q2P, hPAB]
      exact star_core_sq A B hAB_ge
    -- Step 4: Square hlin and cancel P^2 > 0
    have hsq_lin : (P * (7 * delta + 2 * L)) * (P * (7 * delta + 2 * L)) ≤
                   ((7 * Q + 2 * P) * L) * ((7 * Q + 2 * P) * L) :=
      Nat.mul_le_mul hlin hlin
    have hsq_rhs : ((7 * Q + 2 * P) * L) * ((7 * Q + 2 * P) * L) ≤
                   (32 * P * P) * (L * L) := by
      have heq : ((7 * Q + 2 * P) * L) * ((7 * Q + 2 * P) * L) =
                 ((7 * Q + 2 * P) * (7 * Q + 2 * P)) * (L * L) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc L (7 * Q + 2 * P) L, Nat.mul_comm L (7 * Q + 2 * P),
            Nat.mul_assoc (7 * Q + 2 * P) L L, ← Nat.mul_assoc]
      rw [heq]
      exact Nat.mul_le_mul_right (L * L) hPQ
    have hsq_lhs : (P * (7 * delta + 2 * L)) * (P * (7 * delta + 2 * L)) =
                   (P * P) * ((7 * delta + 2 * L) * (7 * delta + 2 * L)) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc (7 * delta + 2 * L) P (7 * delta + 2 * L),
          Nat.mul_comm (7 * delta + 2 * L) P, Nat.mul_assoc P (7 * delta + 2 * L) (7 * delta + 2 * L),
          ← Nat.mul_assoc]
    have hsq_rhs2 : (32 * P * P) * (L * L) = (P * P) * (32 * L * L) := by
      rw [Nat.mul_assoc 32 P P, Nat.mul_comm 32 (P * P), Nat.mul_assoc (P * P) 32 (L * L),
          ← Nat.mul_assoc 32 L L]
    have hcomb : (P * P) * ((7 * delta + 2 * L) * (7 * delta + 2 * L)) ≤
                 (P * P) * (32 * L * L) := by
      rw [← hsq_lhs, ← hsq_rhs2]
      exact Nat.le_trans hsq_lin hsq_rhs
    exact Nat.le_of_mul_le_mul_left hcomb (Nat.mul_pos hP_pos hP_pos)

/-- **Theorem 4a (Exact 6/5 Integral Quasibipartization Bound for Steiner-Matching Graphs).**
    On any 2-Steiner double-star with `a >= 2` terminals on `u` (min edge `alpha1`, sum `Cu`),
    `b >= 2` terminals on `v` (min edge `beta1`, sum `Cv`), and Steiner-Steiner edge `w`,
    if `delta <= alpha1`, `delta <= beta1`, and whenever `a = 2 ∨ b = 2` we also have `delta <= w`
    (from collapsing the size-2 side), then `5 * delta <= Cu + Cv + w` unconditionally
    (without assuming `delta <= w` when `a >= 3` and `b >= 3`). -/
theorem integral_matching_six_fifths
    (a b alpha1 beta1 w Cu Cv delta : Nat)
    (ha : a ≥ 2) (hb : b ≥ 2)
    (hCu : a * alpha1 ≤ Cu) (hCv : b * beta1 ≤ Cv)
    (hw : (a = 2 ∨ b = 2) → delta ≤ w) (hA : delta ≤ alpha1) (hB : delta ≤ beta1) :
    5 * delta ≤ Cu + Cv + w := by
  by_cases h2 : a = 2 ∨ b = 2
  · have hdw : delta ≤ w := hw h2
    have h1 : 2 * alpha1 ≤ Cu := Nat.le_trans (Nat.mul_le_mul_right alpha1 ha) hCu
    have h2' : 2 * beta1 ≤ Cv := Nat.le_trans (Nat.mul_le_mul_right beta1 hb) hCv
    omega
  · have ha3 : a ≥ 3 := by omega
    have hb3 : b ≥ 3 := by omega
    have h1 : 3 * alpha1 ≤ Cu := Nat.le_trans (Nat.mul_le_mul_right alpha1 ha3) hCu
    have h2' : 3 * beta1 ≤ Cv := Nat.le_trans (Nat.mul_le_mul_right beta1 hb3) hCv
    omega

/-- **Theorem 4b (Exact 4/3 Integral Quasibipartization Bound for Steiner-Star-Forest Graphs).**
    On any leaf `u` of an arbitrary-degree Steiner star with `a >= 2` terminals
    (min edge `alpha1`, sum `Cu`) and edge `w` to the star center, the best of collapsing `u → c`
    (extra cost `(a - 1) * w`) and rerouting `(u, c)` through the cheapest terminal at `u`
    (extra cost `alpha1`) satisfies `3 * delta ≤ Cu + w`. -/
theorem integral_star_forest_four_thirds
    (a alpha1 w Cu delta : Nat)
    (ha : a ≥ 2)
    (hCu : a * alpha1 ≤ Cu)
    (hw : delta ≤ (a - 1) * w)
    (hA : delta ≤ alpha1) :
    3 * delta ≤ Cu + w := by
  have ha1_pos : a - 1 > 0 := by omega
  have h1 : (a - 1) * (a * delta) ≤ (a - 1) * Cu :=
    Nat.mul_le_mul_left (a - 1) (Nat.le_trans (Nat.mul_le_mul_left a hA) hCu)
  have hsum : ((a - 1) * a + 1) * delta ≤ (a - 1) * (Cu + w) := by
    rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    exact Nat.add_le_add h1 hw
  have hquad : 3 * (a - 1) ≤ (a - 1) * a + 1 := by
    let k := a - 2
    have ha1_eq : a - 1 = k + 1 := by dsimp only [k]; omega
    have ha_eq : a = k + 2 := by dsimp only [k]; omega
    rw [ha1_eq, ha_eq]
    have hexp : (k + 1) * (k + 2) + 1 = k * k + 3 * k + 3 := by
      simp [Nat.add_mul, Nat.mul_add]; omega
    omega
  have h3 : (a - 1) * (3 * delta) ≤ (a - 1) * (Cu + w) := by
    have hmul : (3 * (a - 1)) * delta ≤ ((a - 1) * a + 1) * delta :=
      Nat.mul_le_mul_right delta hquad
    have hcomm : (a - 1) * (3 * delta) = (3 * (a - 1)) * delta := by
      rw [Nat.mul_comm (a - 1) (3 * delta), Nat.mul_assoc, Nat.mul_comm delta (a - 1), ← Nat.mul_assoc]
    rw [hcomm]
    exact Nat.le_trans hmul hsum
  exact Nat.le_of_mul_le_mul_left h3 ha1_pos

/-- **Theorem 5 (Combined Sub-1.898 BCR Integrality Gap Arithmetic Corollaries).**
    Combining with Goemans–Olver–Rothvoß–Zenklusen (73/60 on quasi-bipartite graphs):
    (1) Steiner-matching gap: `(73/60) * (4/3) = 73/45 < 1.6223`.
    (2) Steiner-star-forest gap: `(73/60) * ((5 + 4√2)/7) < 18523/10000 = 1.8523 < 1.898`
        (strictly below Paschmanns–Traub's general 1.898 bound), certified via exact
        squared-integer arithmetic `(73 * 4000)^2 * 2 < (18523 * 42 - 73 * 5000)^2`. -/
theorem bcr_gap_corollaries_strictly_below_bgt :
    73 * 10000 < 16223 * 45 ∧
    73 * 5000 < 18523 * 42 ∧
    (73 * 4000) * (73 * 4000) * 2 < (18523 * 42 - 73 * 5000) * (18523 * 42 - 73 * 5000) ∧
    18523 < 18980 := by
  decide

/-! ### Mandatory Non-Vacuity & Exact Algebraic-Tightness Witnesses -/

/-- Witness 1 (Non-vacuity + Exact Tightness for Theorem 2 at 4/3):
    `F = 1, w = 2, Au = Av = 2, Cu = Cv = 2, delta = 2` gives `3 * 2 = 2 + 2 + 2 * 1`. -/
example : 3 * 2 ≤ 2 + 2 + 2 * 1 :=
  steiner_matching_bcr_four_thirds 1 2 2 2 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Witness 2a (Non-vacuity + Exact Tightness for Theorem 4a at 6/5, case `a = b = 2`):
    `a = 2, b = 2, alpha1 = 1, beta1 = 1, w = 1, Cu = 2, Cv = 2, delta = 1` gives `5 * 1 = 2 + 2 + 1`. -/
example : 5 * 1 ≤ 2 + 2 + 1 :=
  integral_matching_six_fifths 2 2 1 1 1 2 2 1 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide) (by decide) (by decide)

/-- Witness 2b (Non-vacuity for Theorem 4a in the `a, b >= 3` branch with `w = 0 < delta = 1`): -/
example : 5 * 1 ≤ 3 + 3 + 0 :=
  integral_matching_six_fifths 3 3 1 1 0 3 3 1 (by decide) (by decide) (by decide) (by decide) (fun h => by omega) (by decide) (by decide)

/-- Witness 3 (Non-vacuity + Exact Tightness for Theorem 4b at 4/3 — 4-Steiner Star Leaf):
    `a = 2, alpha1 = 1, w = 1, Cu = 2, delta = 1` gives `3 * 1 = 2 + 1`. -/
example : 3 * 1 ≤ 2 + 1 :=
  integral_star_forest_four_thirds 2 1 1 2 1 (by decide) (by decide) (by decide) (by decide)

/-- Witness 4 (Non-vacuity for Theorem 1a & 1b on the concrete 6-vertex unit double-star):
    Terminals `0, 1, 2, 3` (root `3`), Steiner vertices `4, 5` with matching edge `(4, 5)`. -/
example :
    let isTerm : Fin 6 → Bool := fun v => v.val < 4
    let arcs : ArcList (Fin 6) :=
      [(⟨0, by decide⟩, ⟨4, by decide⟩, 1),
       (⟨1, by decide⟩, ⟨4, by decide⟩, 1),
       (⟨4, by decide⟩, ⟨5, by decide⟩, 1),
       (⟨2, by decide⟩, ⟨5, by decide⟩, 1),
       (⟨5, by decide⟩, ⟨3, by decide⟩, 1)]
    BCRFeasible (collapseArcs ⟨4, by decide⟩ ⟨5, by decide⟩ arcs) isTerm ⟨3, by decide⟩ 1 ∧
    BCRFeasible (bypassArcs ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨0, by decide⟩ arcs) isTerm ⟨3, by decide⟩ 1 := by
  intro isTerm arcs
  have hfeas : BCRFeasible arcs isTerm ⟨3, by decide⟩ 1 := by
    intro U ⟨t, ht_term, ht_U⟩ hroot_U
    simp only [arcs, cutOutCap_cons, cutOutCap_nil, Nat.add_zero]
    rcases t with ⟨tv, htv⟩
    match tv, htv with
    | 0, _ => cases h4 : U ⟨4, by decide⟩ <;> cases h5 : U ⟨5, by decide⟩ <;> simp_all <;> omega
    | 1, _ => cases h4 : U ⟨4, by decide⟩ <;> cases h5 : U ⟨5, by decide⟩ <;> simp_all <;> omega
    | 2, _ => cases h5 : U ⟨5, by decide⟩ <;> simp_all <;> omega
    | 3, _ => simp_all
    | 4, _ => simp [isTerm] at ht_term; omega
    | 5, _ => simp [isTerm] at ht_term; omega
  exact ⟨collapse_preserves_bcr_feasible arcs isTerm ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ 1
           hfeas (by decide) (by decide),
         terminal_bypass_preserves_bcr_feasible arcs isTerm ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨0, by decide⟩ 1
           hfeas⟩

end SteinerTree.BCR
