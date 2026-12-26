/-
  SteinerTree/Rectilinear/Metric.lean
  Foundations for d-dimensional Rectilinear (L1) Steiner Trees over ℤ^d.
  Zero external dependencies (Lean 4 core only).
-/

namespace SteinerTree.Rectilinear

/-- A point in ℤ^d represented as a function `Fin d → Int`. -/
abbrev Point (d : Nat) := Fin d → Int

/-- Origin in ℤ^d. -/
def origin (d : Nat) : Point d := fun _ => 0

/-- Sum of a function `Fin d → Nat`. -/
def sumFin : {d : Nat} → (Fin d → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFin (fun i => f i.succ)

theorem sumFin_zero {d : Nat} : sumFin (fun (_ : Fin d) => 0) = 0 := by
  induction d with
  | zero => rfl
  | succ k ih => simp [sumFin, ih]

theorem sumFin_add {d : Nat} (f g : Fin d → Nat) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp [sumFin, ih]
    omega

theorem sumFin_le {d : Nat} {f g : Fin d → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction d with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    have h0 : f 0 ≤ g 0 := h 0
    have hrest : sumFin (fun i => f i.succ) ≤ sumFin (fun i => g i.succ) :=
      ih (fun i => h i.succ)
    omega

theorem sumFin_congr {d : Nat} {f g : Fin d → Nat} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, h 0]
    rw [ih (fun i => h i.succ)]

/-- The L1 (Manhattan) distance between two points in ℤ^d. -/
def l1Dist {d : Nat} (p q : Point d) : Nat :=
  sumFin (fun i => Int.natAbs (p i - q i))

theorem l1Dist_self {d : Nat} (p : Point d) : l1Dist p p = 0 := by
  unfold l1Dist
  have h : (fun i : Fin d => Int.natAbs (p i - p i)) = (fun _ => 0) := by
    funext i
    simp
  rw [h, sumFin_zero]

theorem l1Dist_symm {d : Nat} (p q : Point d) : l1Dist p q = l1Dist q p := by
  unfold l1Dist
  apply sumFin_congr
  intro i
  have : q i - p i = -(p i - q i) := by omega
  rw [this, Int.natAbs_neg]

theorem natAbs_sub_triangle (a b c : Int) :
    Int.natAbs (a - c) ≤ Int.natAbs (a - b) + Int.natAbs (b - c) := by
  omega

theorem l1Dist_triangle {d : Nat} (p q r : Point d) :
    l1Dist p r ≤ l1Dist p q + l1Dist q r := by
  unfold l1Dist
  rw [← sumFin_add]
  apply sumFin_le
  intro i
  exact natAbs_sub_triangle (p i) (q i) (r i)

/-- 1D edge-set length for a coordinate assignment `f : Nat → Int`. -/
def edgeLen1D (f : Nat → Int) : List (Nat × Nat) → Nat
  | [] => 0
  | (u, v) :: rest => Int.natAbs (f u - f v) + edgeLen1D f rest

/-- Total d-dimensional L1 length of an edge list for vertex positions `pos : Nat → Point d`. -/
def l1TreeLen {d : Nat} (pos : Nat → Point d) : List (Nat × Nat) → Nat
  | [] => 0
  | (u, v) :: rest => l1Dist (pos u) (pos v) + l1TreeLen pos rest

/-- Exact coordinate-axis separability of L1 tree length:
    the d-dimensional L1 length equals the sum of 1D lengths across all d axes. -/
theorem l1TreeLen_eq_sum_axes {d : Nat} (pos : Nat → Point d) (edges : List (Nat × Nat)) :
    l1TreeLen pos edges = sumFin (fun k => edgeLen1D (fun v => pos v k) edges) := by
  induction edges with
  | nil =>
    simp [l1TreeLen, edgeLen1D, sumFin_zero]
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    simp only [l1TreeLen, edgeLen1D, l1Dist]
    rw [ih, ← sumFin_add]

end SteinerTree.Rectilinear
