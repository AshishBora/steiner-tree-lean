/-
  SteinerTree/Rectilinear/HananGrid.lean
  Zero-dependency Lean 4 proof of the d-Dimensional Hanan Grid Theorem (all d ≥ 1)
  and its Box-Obstacle Extended Hanan Grid Generalization.

  Proof method: 1D affine-sliding coordinate-snap lemma applied independently along
  each coordinate axis via `l1TreeLen_eq_sum_axes`.
-/

import SteinerTree.Rectilinear.Metric

namespace SteinerTree.Rectilinear

/-- Count of vertices in `verts` whose coordinate `f v` is NOT in the allowed list `allowed`. -/
def countOutside (allowed : List Int) (f : Nat → Int) : List Nat → Nat
  | [] => 0
  | v :: rest => (if f v ∈ allowed then 0 else 1) + countOutside allowed f rest

theorem countOutside_eq_zero_iff (allowed : List Int) (f : Nat → Int) (verts : List Nat) :
    countOutside allowed f verts = 0 ↔ ∀ v ∈ verts, f v ∈ allowed := by
  induction verts with
  | nil => simp [countOutside]
  | cons v rest ih =>
    simp only [countOutside, List.mem_cons]
    constructor
    · intro h w hw
      by_cases hv : f v ∈ allowed
      · simp only [hv, ↓reduceIte, Nat.zero_add] at h
        rcases hw with rfl | hrest
        · exact hv
        · exact ih.mp h w hrest
      · simp only [hv, ↓reduceIte] at h
        omega
    · intro h
      have hv : f v ∈ allowed := h v (Or.inl rfl)
      simp only [hv, ↓reduceIte, Nat.zero_add]
      exact ih.mpr (fun w hw => h w (Or.inr hw))

/-- Shift every vertex currently at coordinate `c` to target coordinate `t`. -/
def shiftCoord (f : Nat → Int) (c t : Int) : Nat → Int :=
  fun v => if f v = c then t else f v

theorem shiftCoord_preserves_ne (f : Nat → Int) (c t : Int) (v : Nat) (h : f v ≠ c) :
    shiftCoord f c t v = f v := by
  simp [shiftCoord, h]

/-- Count of edges with one endpoint at `c` and the other strictly `< c` (left) or `> c` (right). -/
def leftEdges (f : Nat → Int) (c : Int) : List (Nat × Nat) → Nat
  | [] => 0
  | (u, v) :: rest =>
    (if (f u = c ∧ f v < c) ∨ (f v = c ∧ f u < c) then 1 else 0) + leftEdges f c rest

def rightEdges (f : Nat → Int) (c : Int) : List (Nat × Nat) → Nat
  | [] => 0
  | (u, v) :: rest =>
    (if (f u = c ∧ f v > c) ∨ (f v = c ∧ f u > c) then 1 else 0) + rightEdges f c rest

/-- Key 1D Affine-Sliding Lemma (Downward):
    If no edge endpoint lies strictly between `a` and `c` (i.e., `a < c` and every endpoint
    in `edges` with `f w < c` satisfies `f w ≤ a`), and `leftEdges ≥ rightEdges`, then
    shifting all vertices at `c` down to `a` does not increase `edgeLen1D`. -/
theorem edgeLen1D_shift_down (f : Nat → Int) (a c : Int) (edges : List (Nat × Nat))
    (hac : a < c)
    (hgap : ∀ e ∈ edges, (f e.1 < c → f e.1 ≤ a) ∧ (f e.2 < c → f e.2 ≤ a))
    (hbal : rightEdges f c edges ≤ leftEdges f c edges) :
    edgeLen1D (shiftCoord f c a) edges ≤ edgeLen1D f edges := by
  -- Prove exact linear change formula:
  -- edgeLen1D (shiftCoord f c a) edges + leftEdges * (c - a) = edgeLen1D f edges + rightEdges * (c - a)
  suffices h : edgeLen1D (shiftCoord f c a) edges + leftEdges f c edges * Int.natAbs (c - a) =
               edgeLen1D f edges + rightEdges f c edges * Int.natAbs (c - a) by
    have hmul : rightEdges f c edges * Int.natAbs (c - a) ≤ leftEdges f c edges * Int.natAbs (c - a) :=
      Nat.mul_le_mul_right _ hbal
    omega
  clear hbal
  induction edges with
  | nil => simp [edgeLen1D, leftEdges, rightEdges]
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    have he := hgap (u, v) (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hgap x (List.mem_cons_of_mem _ hx))
    simp only [edgeLen1D, leftEdges, rightEdges, shiftCoord]
    by_cases hu : f u = c <;> by_cases hv : f v = c
    · simp only [hu, hv, ↓reduceIte, Int.sub_self, Int.natAbs_zero, Nat.zero_add,
                 Int.lt_irrefl, and_false, or_self]
      exact hrest
    · have hv_lt_or_gt : f v < c ∨ f v > c := by omega
      rcases hv_lt_or_gt with hlt | hgt
      · have hva : f v ≤ a := he.2 hlt
        have hnotgt : ¬(f v > c) := by omega
        simp only [hu, hv, ↓reduceIte, true_and, hlt, true_or, hnotgt, false_and, or_self, Nat.zero_add, Nat.add_mul, Nat.one_mul]
        omega
      · have hnotlt : ¬(f v < c) := by omega
        simp only [hu, hv, ↓reduceIte, true_and, hgt, true_or, hnotlt, false_and, or_self, Nat.zero_add, Nat.add_mul, Nat.one_mul]
        omega
    · have hu_lt_or_gt : f u < c ∨ f u > c := by omega
      rcases hu_lt_or_gt with hlt | hgt
      · have hua : f u ≤ a := he.1 hlt
        have hnotgt : ¬(f u > c) := by omega
        simp only [hu, hv, ↓reduceIte, true_and, hlt, or_true, hnotgt, false_and, or_self, Nat.zero_add, Nat.add_mul, Nat.one_mul]
        omega
      · have hnotlt : ¬(f u < c) := by omega
        simp only [hu, hv, ↓reduceIte, true_and, hgt, or_true, hnotlt, false_and, or_self, Nat.zero_add, Nat.add_mul, Nat.one_mul]
        omega
    · simp only [hu, hv, ↓reduceIte, false_and, or_self, Nat.zero_add]
      omega

/-- Key 1D Affine-Sliding Lemma (Upward):
    If `c < b`, no edge endpoint lies strictly between `c` and `b`, and `leftEdges ≤ rightEdges`,
    then shifting all vertices at `c` up to `b` does not increase `edgeLen1D`. -/
theorem edgeLen1D_shift_up (f : Nat → Int) (c b : Int) (edges : List (Nat × Nat))
    (hcb : c < b)
    (hgap : ∀ e ∈ edges, (c < f e.1 → b ≤ f e.1) ∧ (c < f e.2 → b ≤ f e.2))
    (hbal : leftEdges f c edges ≤ rightEdges f c edges) :
    edgeLen1D (shiftCoord f c b) edges ≤ edgeLen1D f edges := by
  suffices h : edgeLen1D (shiftCoord f c b) edges + rightEdges f c edges * Int.natAbs (b - c) =
               edgeLen1D f edges + leftEdges f c edges * Int.natAbs (b - c) by
    have hmul : leftEdges f c edges * Int.natAbs (b - c) ≤ rightEdges f c edges * Int.natAbs (b - c) :=
      Nat.mul_le_mul_right _ hbal
    omega
  clear hbal
  induction edges with
  | nil => simp [edgeLen1D, leftEdges, rightEdges]
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    have he := hgap (u, v) (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hgap x (List.mem_cons_of_mem _ hx))
    simp only [edgeLen1D, leftEdges, rightEdges, shiftCoord]
    by_cases hu : f u = c <;> by_cases hv : f v = c
    · simp only [hu, hv, ↓reduceIte, Int.sub_self, Int.natAbs_zero, Nat.zero_add,
                 Int.lt_irrefl, and_false, or_self]
      exact hrest
    · have hv_lt_or_gt : f v < c ∨ f v > c := by omega
      rcases hv_lt_or_gt with hlt | hgt
      · have hnotgt : ¬(f v > c) := by omega
        simp only [hu, hv, ↓reduceIte, true_and, hlt, true_or, hnotgt, false_and, or_self, Nat.zero_add, Nat.add_mul, Nat.one_mul]
        omega
      · have hvb : b ≤ f v := he.2 hgt
        have hnotlt : ¬(f v < c) := by omega
        simp only [hu, hv, ↓reduceIte, true_and, hgt, true_or, hnotlt, false_and, or_self, Nat.zero_add, Nat.add_mul, Nat.one_mul]
        omega
    · have hu_lt_or_gt : f u < c ∨ f u > c := by omega
      rcases hu_lt_or_gt with hlt | hgt
      · have hnotgt : ¬(f u > c) := by omega
        simp only [hu, hv, ↓reduceIte, true_and, hlt, or_true, hnotgt, false_and, or_self, Nat.zero_add, Nat.add_mul, Nat.one_mul]
        omega
      · have hub : b ≤ f u := he.1 hgt
        have hnotlt : ¬(f u < c) := by omega
        simp only [hu, hv, ↓reduceIte, true_and, hgt, or_true, hnotlt, false_and, or_self, Nat.zero_add, Nat.add_mul, Nat.one_mul]
        omega
    · simp only [hu, hv, ↓reduceIte, false_and, or_self, Nat.zero_add]
      omega

/-- Maximum of a non-empty list of integers. -/
def maxList : (xs : List Int) → xs ≠ [] → Int
  | [x], _ => x
  | x :: y :: rest, _ =>
    let m := maxList (y :: rest) (List.cons_ne_nil _ _)
    if x ≤ m then m else x

theorem maxList_mem (xs : List Int) (hne : xs ≠ []) : maxList xs hne ∈ xs := by
  match xs with
  | [x] => simp [maxList]
  | x :: y :: rest =>
    simp only [maxList]
    have ih := maxList_mem (y :: rest) (List.cons_ne_nil _ _)
    by_cases h : x ≤ maxList (y :: rest) (List.cons_ne_nil _ _)
    · simp only [h, ↓reduceIte]; exact List.mem_cons_of_mem x ih
    · simp only [h, ↓reduceIte]; exact List.mem_cons_self ..

theorem le_maxList (xs : List Int) (hne : xs ≠ []) : ∀ x ∈ xs, x ≤ maxList xs hne := by
  match xs with
  | [x] =>
    intro z hz
    simp only [List.mem_singleton] at hz
    subst hz; simp [maxList]
  | x :: y :: rest =>
    intro z hz
    simp only [maxList]
    have ih := le_maxList (y :: rest) (List.cons_ne_nil _ _)
    rcases List.mem_cons.mp hz with rfl | hrest
    · by_cases h : z ≤ maxList (y :: rest) (List.cons_ne_nil _ _) <;> simp only [h, ↓reduceIte] <;> omega
    · have hz' := ih z hrest
      by_cases h : x ≤ maxList (y :: rest) (List.cons_ne_nil _ _) <;> simp only [h, ↓reduceIte] <;> omega

/-- Minimum of a non-empty list of integers. -/
def minList : (xs : List Int) → xs ≠ [] → Int
  | [x], _ => x
  | x :: y :: rest, _ =>
    let m := minList (y :: rest) (List.cons_ne_nil _ _)
    if x ≤ m then x else m

theorem minList_mem (xs : List Int) (hne : xs ≠ []) : minList xs hne ∈ xs := by
  match xs with
  | [x] => simp [minList]
  | x :: y :: rest =>
    simp only [minList]
    have ih := minList_mem (y :: rest) (List.cons_ne_nil _ _)
    by_cases h : x ≤ minList (y :: rest) (List.cons_ne_nil _ _)
    · simp only [h, ↓reduceIte]; exact List.mem_cons_self ..
    · simp only [h, ↓reduceIte]; exact List.mem_cons_of_mem x ih

theorem minList_le (xs : List Int) (hne : xs ≠ []) : ∀ x ∈ xs, minList xs hne ≤ x := by
  match xs with
  | [x] =>
    intro z hz
    simp only [List.mem_singleton] at hz
    subst hz; simp [minList]
  | x :: y :: rest =>
    intro z hz
    simp only [minList]
    have ih := minList_le (y :: rest) (List.cons_ne_nil _ _)
    rcases List.mem_cons.mp hz with rfl | hrest
    · by_cases h : z ≤ minList (y :: rest) (List.cons_ne_nil _ _) <;> simp only [h, ↓reduceIte] <;> omega
    · have hz' := ih z hrest
      by_cases h : x ≤ minList (y :: rest) (List.cons_ne_nil _ _) <;> simp only [h, ↓reduceIte] <;> omega

/-- Every edge endpoint with `f w < c` contributes to `leftEdges` = 0 if no endpoint is `< c`. -/
theorem leftEdges_eq_zero (f : Nat → Int) (c : Int) (edges : List (Nat × Nat))
    (h : ∀ e ∈ edges, ¬(f e.1 < c) ∧ ¬(f e.2 < c)) :
    leftEdges f c edges = 0 := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    have he := h (u, v) (List.mem_cons_self ..)
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [leftEdges, he.1, he.2, hrest]

theorem rightEdges_eq_zero (f : Nat → Int) (c : Int) (edges : List (Nat × Nat))
    (h : ∀ e ∈ edges, ¬(f e.1 > c) ∧ ¬(f e.2 > c)) :
    rightEdges f c edges = 0 := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    have he := h (u, v) (List.mem_cons_self ..)
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [rightEdges, he.1, he.2, hrest]

/-- **1D Coordinate Snap Lemma:**
    Given any non-empty list `allowed` of allowed coordinates (e.g., terminal coordinates or
    terminal + obstacle boundary coordinates) and any finite list `extra` of extra coordinates
    covering all edge endpoints of `f`, there exists `f' : Nat → Int` such that:
    1. `f'` agrees with `f` on every vertex already in `allowed`,
    2. every vertex in `allowed ∪ extra` is mapped into `allowed`,
    3. `edgeLen1D f' edges ≤ edgeLen1D f edges`. -/
theorem snap1D_exists (allowed : List Int) (hne : allowed ≠ []) (edges : List (Nat × Nat)) :
    ∀ (extra : List Int) (f : Nat → Int),
      (∀ e ∈ edges, (f e.1 ∈ allowed ∨ f e.1 ∈ extra) ∧ (f e.2 ∈ allowed ∨ f e.2 ∈ extra)) →
      ∃ f' : Nat → Int,
        (∀ v, f v ∈ allowed → f' v = f v) ∧
        (∀ v, f v ∈ allowed ∨ f v ∈ extra → f' v ∈ allowed) ∧
        edgeLen1D f' edges ≤ edgeLen1D f edges := by
  intro extra
  induction extra with
  | nil =>
    intro f hcov
    exact ⟨f, fun _ _ => rfl, fun _ hv => hv.elim id (fun h => nomatch h), Nat.le_refl _⟩
  | cons c rest ih =>
    intro f hcov
    by_cases hc : c ∈ allowed ∨ c ∈ rest
    · -- c is already in allowed ∪ rest, so `rest` alone covers everything
      have hcov' : ∀ e ∈ edges, (f e.1 ∈ allowed ∨ f e.1 ∈ rest) ∧ (f e.2 ∈ allowed ∨ f e.2 ∈ rest) := by
        intro e he
        rcases hcov e he with ⟨h1, h2⟩
        constructor
        · rcases h1 with h1 | h1
          · exact Or.inl h1
          · rcases List.mem_cons.mp h1 with rfl | hr
            · exact hc
            · exact Or.inr hr
        · rcases h2 with h2 | h2
          · exact Or.inl h2
          · rcases List.mem_cons.mp h2 with rfl | hr
            · exact hc
            · exact Or.inr hr
      rcases ih f hcov' with ⟨f', hpres, hmap, hlen⟩
      refine ⟨f', hpres, ?_, hlen⟩
      intro v hv
      apply hmap
      rcases hv with hv | hv
      · exact Or.inl hv
      · rcases List.mem_cons.mp hv with rfl | hr
        · exact hc
        · exact Or.inr hr
    · -- c ∉ allowed ∧ c ∉ rest
      have hc_not_allowed : c ∉ allowed := fun h => hc (Or.inl h)
      have hc_not_rest : c ∉ rest := fun h => hc (Or.inr h)
      let pool := allowed ++ rest
      have hpool_ne : pool ≠ [] := by
        intro h
        have := List.append_eq_nil_iff.mp h
        exact hne this.1
      have hc_not_pool : c ∉ pool := by
        intro h
        rcases List.mem_append.mp h with h1 | h2
        · exact hc_not_allowed h1
        · exact hc_not_rest h2
      -- Helper: any x ∈ allowed ∨ x ∈ c :: rest with x ≠ c lies in pool
      have mem_pool_of_ne : ∀ x, (x ∈ allowed ∨ x ∈ c :: rest) → x ≠ c → x ∈ pool := by
        intro x hx hne_c
        rcases hx with h1 | h2
        · exact List.mem_append.mpr (Or.inl h1)
        · rcases List.mem_cons.mp h2 with rfl | hr
          · exact absurd rfl hne_c
          · exact List.mem_append.mpr (Or.inr hr)
      -- Split pool into strictly below c and strictly above c
      let below := pool.filter (fun x => decide (x < c))
      let above := pool.filter (fun x => decide (c < x))
      -- Choose target `t ∈ pool` so that shifting `c ↦ t` does not increase `edgeLen1D`
      have hstep : ∃ t ∈ pool, edgeLen1D (shiftCoord f c t) edges ≤ edgeLen1D f edges := by
        by_cases hbelow : below = []
        · -- Every element of pool is > c, so above ≠ []
          have habove_ne : above ≠ [] := by
            intro hab
            cases hpl : pool with
            | nil => exact hpool_ne hpl
            | cons x xs =>
              have hx_mem : x ∈ pool := by rw [hpl]; exact List.mem_cons_self ..
              have hx_ne : x ≠ c := fun heq => hc_not_pool (heq ▸ hx_mem)
              by_cases hlt : x < c
              · have : x ∈ below := List.mem_filter.mpr ⟨hx_mem, by simp [hlt]⟩
                rw [hbelow] at this; cases this
              · have hgt : c < x := by omega
                have : x ∈ above := List.mem_filter.mpr ⟨hx_mem, by simp [hgt]⟩
                rw [hab] at this; cases this
          let b := minList above habove_ne
          have hb_mem_above : b ∈ above := minList_mem above habove_ne
          have hb_mem_pool : b ∈ pool := (List.mem_filter.mp hb_mem_above).1
          have hcb : c < b := of_decide_eq_true (List.mem_filter.mp hb_mem_above).2
          have hno_lt : ∀ e ∈ edges, ¬(f e.1 < c) ∧ ¬(f e.2 < c) := by
            intro e he
            rcases hcov e he with ⟨h1, h2⟩
            constructor
            · intro hlt
              have hp : f e.1 ∈ pool := mem_pool_of_ne (f e.1) h1 (by omega)
              have : f e.1 ∈ below := List.mem_filter.mpr ⟨hp, by simp [hlt]⟩
              rw [hbelow] at this; cases this
            · intro hlt
              have hp : f e.2 ∈ pool := mem_pool_of_ne (f e.2) h2 (by omega)
              have : f e.2 ∈ below := List.mem_filter.mpr ⟨hp, by simp [hlt]⟩
              rw [hbelow] at this; cases this
          have hleft0 : leftEdges f c edges = 0 := leftEdges_eq_zero f c edges hno_lt
          have hgap : ∀ e ∈ edges, (c < f e.1 → b ≤ f e.1) ∧ (c < f e.2 → b ≤ f e.2) := by
            intro e he
            rcases hcov e he with ⟨h1, h2⟩
            constructor
            · intro hgt
              have hp : f e.1 ∈ pool := mem_pool_of_ne (f e.1) h1 (by omega)
              exact minList_le above habove_ne (f e.1) (List.mem_filter.mpr ⟨hp, by simp [hgt]⟩)
            · intro hgt
              have hp : f e.2 ∈ pool := mem_pool_of_ne (f e.2) h2 (by omega)
              exact minList_le above habove_ne (f e.2) (List.mem_filter.mpr ⟨hp, by simp [hgt]⟩)
          exact ⟨b, hb_mem_pool, edgeLen1D_shift_up f c b edges hcb hgap (by omega)⟩
        · by_cases habove : above = []
          · -- Every element of pool is < c, and below ≠ []
            let a := maxList below hbelow
            have ha_mem_below : a ∈ below := maxList_mem below hbelow
            have ha_mem_pool : a ∈ pool := (List.mem_filter.mp ha_mem_below).1
            have hac : a < c := of_decide_eq_true (List.mem_filter.mp ha_mem_below).2
            have hno_gt : ∀ e ∈ edges, ¬(f e.1 > c) ∧ ¬(f e.2 > c) := by
              intro e he
              rcases hcov e he with ⟨h1, h2⟩
              constructor
              · intro hgt
                have hp : f e.1 ∈ pool := mem_pool_of_ne (f e.1) h1 (by omega)
                have : f e.1 ∈ above := List.mem_filter.mpr ⟨hp, by simp [show c < f e.1 by omega]⟩
                rw [habove] at this; cases this
              · intro hgt
                have hp : f e.2 ∈ pool := mem_pool_of_ne (f e.2) h2 (by omega)
                have : f e.2 ∈ above := List.mem_filter.mpr ⟨hp, by simp [show c < f e.2 by omega]⟩
                rw [habove] at this; cases this
            have hright0 : rightEdges f c edges = 0 := rightEdges_eq_zero f c edges hno_gt
            have hgap : ∀ e ∈ edges, (f e.1 < c → f e.1 ≤ a) ∧ (f e.2 < c → f e.2 ≤ a) := by
              intro e he
              rcases hcov e he with ⟨h1, h2⟩
              constructor
              · intro hlt
                have hp : f e.1 ∈ pool := mem_pool_of_ne (f e.1) h1 (by omega)
                exact le_maxList below hbelow (f e.1) (List.mem_filter.mpr ⟨hp, by simp [hlt]⟩)
              · intro hlt
                have hp : f e.2 ∈ pool := mem_pool_of_ne (f e.2) h2 (by omega)
                exact le_maxList below hbelow (f e.2) (List.mem_filter.mpr ⟨hp, by simp [hlt]⟩)
            exact ⟨a, ha_mem_pool, edgeLen1D_shift_down f a c edges hac hgap (by omega)⟩
          · -- Both below ≠ [] and above ≠ []
            let a := maxList below hbelow
            let b := minList above habove
            have ha_mem_below : a ∈ below := maxList_mem below hbelow
            have hb_mem_above : b ∈ above := minList_mem above habove
            have ha_mem_pool : a ∈ pool := (List.mem_filter.mp ha_mem_below).1
            have hb_mem_pool : b ∈ pool := (List.mem_filter.mp hb_mem_above).1
            have hac : a < c := of_decide_eq_true (List.mem_filter.mp ha_mem_below).2
            have hcb : c < b := of_decide_eq_true (List.mem_filter.mp hb_mem_above).2
            by_cases hbal : rightEdges f c edges ≤ leftEdges f c edges
            · have hgap : ∀ e ∈ edges, (f e.1 < c → f e.1 ≤ a) ∧ (f e.2 < c → f e.2 ≤ a) := by
                intro e he
                rcases hcov e he with ⟨h1, h2⟩
                constructor
                · intro hlt
                  have hp : f e.1 ∈ pool := mem_pool_of_ne (f e.1) h1 (by omega)
                  exact le_maxList below hbelow (f e.1) (List.mem_filter.mpr ⟨hp, by simp [hlt]⟩)
                · intro hlt
                  have hp : f e.2 ∈ pool := mem_pool_of_ne (f e.2) h2 (by omega)
                  exact le_maxList below hbelow (f e.2) (List.mem_filter.mpr ⟨hp, by simp [hlt]⟩)
              exact ⟨a, ha_mem_pool, edgeLen1D_shift_down f a c edges hac hgap hbal⟩
            · have hbal' : leftEdges f c edges ≤ rightEdges f c edges := by omega
              have hgap : ∀ e ∈ edges, (c < f e.1 → b ≤ f e.1) ∧ (c < f e.2 → b ≤ f e.2) := by
                intro e he
                rcases hcov e he with ⟨h1, h2⟩
                constructor
                · intro hgt
                  have hp : f e.1 ∈ pool := mem_pool_of_ne (f e.1) h1 (by omega)
                  exact minList_le above habove (f e.1) (List.mem_filter.mpr ⟨hp, by simp [hgt]⟩)
                · intro hgt
                  have hp : f e.2 ∈ pool := mem_pool_of_ne (f e.2) h2 (by omega)
                  exact minList_le above habove (f e.2) (List.mem_filter.mpr ⟨hp, by simp [hgt]⟩)
              exact ⟨b, hb_mem_pool, edgeLen1D_shift_up f c b edges hcb hgap hbal'⟩
      rcases hstep with ⟨t, ht_pool, hlen_step⟩
      let f1 := shiftCoord f c t
      have hf1_in : ∀ v, (f v ∈ allowed ∨ f v ∈ c :: rest) → (f1 v ∈ allowed ∨ f1 v ∈ rest) := by
        intro v hv
        simp only [f1, shiftCoord]
        by_cases hvc : f v = c
        · simp only [hvc, ↓reduceIte]
          exact List.mem_append.mp ht_pool
        · simp only [hvc, ↓reduceIte]
          exact List.mem_append.mp (mem_pool_of_ne (f v) hv hvc)
      have hcov1 : ∀ e ∈ edges, (f1 e.1 ∈ allowed ∨ f1 e.1 ∈ rest) ∧ (f1 e.2 ∈ allowed ∨ f1 e.2 ∈ rest) := by
        intro e he
        rcases hcov e he with ⟨h1, h2⟩
        exact ⟨hf1_in e.1 h1, hf1_in e.2 h2⟩
      rcases ih f1 hcov1 with ⟨f', hpres1, hmap1, hlen1⟩
      refine ⟨f', ?_, ?_, Nat.le_trans hlen1 hlen_step⟩
      · intro v hv
        have hvc : f v ≠ c := fun heq => hc_not_allowed (heq ▸ hv)
        have hf1v : f1 v = f v := shiftCoord_preserves_ne f c t v hvc
        rw [hpres1 v (hf1v.symm ▸ hv), hf1v]
      · intro v hv
        exact hmap1 v (hf1_in v hv)

/-- **Theorem B1 & B2 (d-Dimensional Hanan Grid Theorem & Box-Obstacle Extension):**
    For EVERY dimension `d : Nat`, any edge list `edges`, any finite list of vertices `verts`
    covering all edge endpoints, any non-empty per-axis list `allowed k : List Int` (taking
    `allowed k = terminal coordinates along axis k` gives the classical d-dimensional Hanan Grid
    Theorem; taking `allowed k = terminal ∪ box-obstacle boundary coordinates` gives the
    d-dimensional Box-Obstacle Extended Hanan Grid Theorem!), and any vertex placement
    `pos : Nat → Point d`, there exists a placement `pos' : Nat → Point d` such that:
    1. Every vertex whose `k`-th coordinate was in `allowed k` keeps that exact coordinate
       (in particular, all terminals remain completely fixed!),
    2. Every vertex in `verts` is snapped onto the d-dimensional grid `∏_k allowed k`,
    3. `l1TreeLen pos' edges ≤ l1TreeLen pos edges`. -/
theorem d_dimensional_hanan_grid_theorem
    {d : Nat} (allowed : Fin d → List Int) (hne : ∀ k, allowed k ≠ [])
    (verts : List Nat) (edges : List (Nat × Nat))
    (hverts : ∀ e ∈ edges, e.1 ∈ verts ∧ e.2 ∈ verts)
    (pos : Nat → Point d) :
    ∃ pos' : Nat → Point d,
      (∀ v, ∀ k : Fin d, pos v k ∈ allowed k → pos' v k = pos v k) ∧
      (∀ v ∈ verts, ∀ k : Fin d, pos' v k ∈ allowed k) ∧
      l1TreeLen pos' edges ≤ l1TreeLen pos edges := by
  have haxis : ∀ k : Fin d,
      ∃ fk : Nat → Int,
        (∀ v, pos v k ∈ allowed k → fk v = pos v k) ∧
        (∀ v ∈ verts, fk v ∈ allowed k) ∧
        edgeLen1D fk edges ≤ edgeLen1D (fun v => pos v k) edges := by
    intro k
    let extra := verts.map (fun v => pos v k)
    have hcov : ∀ e ∈ edges,
        (pos e.1 k ∈ allowed k ∨ pos e.1 k ∈ extra) ∧
        (pos e.2 k ∈ allowed k ∨ pos e.2 k ∈ extra) := by
      intro e he
      rcases hverts e he with ⟨h1, h2⟩
      exact ⟨Or.inr (List.mem_map.mpr ⟨e.1, h1, rfl⟩),
             Or.inr (List.mem_map.mpr ⟨e.2, h2, rfl⟩)⟩
    rcases snap1D_exists (allowed k) (hne k) edges extra (fun v => pos v k) hcov with
      ⟨fk, hpres, hmap, hlen⟩
    refine ⟨fk, hpres, ?_, hlen⟩
    intro v hv
    exact hmap v (Or.inr (List.mem_map.mpr ⟨v, hv, rfl⟩))
  -- Combine per-axis solutions using Classical.choose (standard axiom only)
  let pos' : Nat → Point d := fun v k => Classical.choose (haxis k) v
  refine ⟨pos', ?_, ?_, ?_⟩
  · intro v k hk
    exact (Classical.choose_spec (haxis k)).1 v hk
  · intro v hv k
    exact (Classical.choose_spec (haxis k)).2.1 v hv
  · rw [l1TreeLen_eq_sum_axes, l1TreeLen_eq_sum_axes]
    apply sumFin_le
    intro k
    exact (Classical.choose_spec (haxis k)).2.2

end SteinerTree.Rectilinear

