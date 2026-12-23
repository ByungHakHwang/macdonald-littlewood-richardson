import QtSelection.LR.Hive.Saturation.Flatspace.CycleDirection
import QtSelection.LR.Hive.Saturation.Flatspace

/-!
# Integer steps in a fixed-boundary hive fibre

The integer slack of a rhombus is its two short-diagonal labels minus
its other two labels. For a closed assignment of increments, its change
is the difference of two parallel edge increments. Thus a direction
with unit-bounded edge increments can lose at most two units of slack:
only rhombi of slack zero or one can obstruct a unit step. This is the
slack calculation underlying Bürgisser–Ikenmeyer, Proposition 3.8.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation

variable {n : ℕ}

/-- The integer-valued rhombus slack on the native hive chart. -/
def intRhombusSlack (r : RhombusIndex n) : (Vertex n → ℤ) →+ ℤ where
  toFun f := f (rhombusSharedVertices r).1 + f (rhombusSharedVertices r).2 -
    (f (rhombusOppositeVertices r).1 + f (rhombusOppositeVertices r).2)
  map_zero' := by simp
  map_add' f g := by simp only [Pi.add_apply]; abel

@[simp] theorem cast_intRhombusSlack (r : RhombusIndex n) (f : Vertex n → ℤ) :
    (intRhombusSlack r f : ℝ) = rhombusSlack r (fun p ↦ (f p : ℝ)) := by
  rw [rhombusSlack_eq_cornerLabels]
  simp [intRhombusSlack]

theorem rhombusConcave_iff_nonneg_intRhombusSlack (f : Vertex n → ℤ) :
    RhombusConcave f ↔ ∀ r, 0 ≤ intRhombusSlack r f := by
  have hCast : RhombusConcave f ↔ RhombusConcave (fun p ↦ (f p : ℝ)) := by
    simp only [RhombusConcave, DiagonalRhombi, VerticalRhombi, HorizontalRhombi,
      ← Int.cast_add, Int.cast_le]
  rw [hCast, rhombusConcave_iff_nonneg_rhombusSlack]
  simp only [← cast_intRhombusSlack]
  constructor <;> intro h r <;> exact_mod_cast h r

/-- Elements of the same normalized fibre agree on the three sides of the
triangle. -/
theorem labels_eq_of_boundary_eq_off_interior {R : Type*} [AddCommGroup R] [Preorder R]
    [IsOrderedAddMonoid R] {b : HiveBoundary n R} (g f : Hive.Fibre b) (p : Vertex n)
    (hp : ¬ IsInterior p) : g.val.val p = f.val.val p := by
  have hb := g.property.trans f.property.symm
  rcases p with ⟨⟨j,i⟩,hji⟩
  have hCover : j = 0 ∨ i = Fin.last n ∨ j = i := by
    by_contra! hn
    exact hp ⟨hn.1, lt_of_le_of_ne hji hn.2.2, hn.2.1⟩
  rcases hCover with rfl | rfl | rfl
  · exact congrFun (Hive.left_eq_of_boundary_eq hb) i
  · exact congrFun (Hive.right_eq_of_boundary_eq hb) j
  · exact congrFun (Hive.diagonal_eq_of_boundary_eq hb) j

end QtSelection.LR.Hive.Fulton

namespace QtSelection.LR.Hive.Saturation.GridIncrements

open Fulton

variable {n : ℕ}

/-- Regard an integer edge assignment as a real assignment on the same edges. -/
def intCast (e : GridIncrements ℤ) : GridIncrements ℝ where
  vertical j i := e.vertical j i
  horizontal j i := e.horizontal j i
  diagonal j i := e.diagonal j i

theorem intCast_closed {e : GridIncrements ℤ} (he : e.Closed n) : e.intCast.Closed n where
  vertical_horizontal j i hji hi := by
    simpa only [intCast, Int.cast_add] using congrArg (fun z : ℤ ↦ (z : ℝ))
      (he.vertical_horizontal j i hji hi)
  horizontal_vertical j i hji hi := by
    simpa only [intCast, Int.cast_add] using congrArg (fun z : ℤ ↦ (z : ℝ))
      (he.horizontal_vertical j i hji hi)

theorem intCast_closed_iff (e : GridIncrements ℤ) : e.intCast.Closed n ↔ e.Closed n := by
  refine ⟨fun he ↦ ⟨?_, ?_⟩, intCast_closed⟩
  · intro j i hji hi
    have h := he.vertical_horizontal j i hji hi
    change (e.diagonal j i : ℝ) = (e.vertical j i : ℝ) + (e.horizontal j (i + 1) : ℝ) at h
    exact_mod_cast h
  · intro j i hji hi
    have h := he.horizontal_vertical j i hji hi
    change (e.diagonal j i : ℝ) = (e.horizontal j i : ℝ) + (e.vertical (j + 1) i : ℝ) at h
    exact_mod_cast h

theorem intCast_potential (e : GridIncrements ℤ) :
    (fun p ↦ ((e.potential n p : ℤ) : ℝ)) = e.intCast.potential n := by
  funext p
  simp [potential, potentialAt, intCast]

/-- The ordered pair of opposite perimeter increments whose difference
gives the slack change. -/
def comparedIncrements (e : GridIncrements ℤ) : RhombusIndex n → ℤ × ℤ
  | .inl ⟨⟨j, i⟩, _⟩ => (e.horizontal j (i + 1), e.horizontal j i)
  | .inr (.inl ⟨⟨j, i⟩, _⟩) => (e.horizontal j i, e.horizontal (j + 1) (i + 1))
  | .inr (.inr ⟨⟨⟨j, i⟩, _⟩, _⟩) => (e.vertical j i, e.vertical (j + 1) (i + 1))

/-- The slack change encoded by an integer edge assignment. -/
def intSlackChange (e : GridIncrements ℤ) (r : RhombusIndex n) : ℤ :=
  (e.comparedIncrements r).1 - (e.comparedIncrements r).2

theorem intRhombusSlack_potential (e : GridIncrements ℤ) (he : e.Closed n)
    (r : RhombusIndex n) : intRhombusSlack r (e.potential n) = e.intSlackChange r := by
  apply Int.cast_injective (α := ℝ)
  rw [cast_intRhombusSlack, intCast_potential]
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hin⟩))
  · rw [e.intCast.potential_rhombusSlack_diagonal]
    simp [intSlackChange, comparedIncrements, intCast]
  · rw [e.intCast.potential_rhombusSlack_vertical]
    simp [intSlackChange, comparedIncrements, intCast]
  · rw [e.intCast.potential_rhombusSlack_horizontal (intCast_closed he)]
    simp [intSlackChange, comparedIncrements, intCast]

/-- Zero boundary increments give a normalized perturbation of the integer
labels with zero boundary slopes. -/
theorem intPotential_boundaryMap_eq_zero (e : GridIncrements ℤ) (he : e.Closed n)
    (hb : e.intCast.BoundaryZero n) : Hive.boundaryMap (e.potential n) = 0 := by
  apply e.potential_boundaryMap_eq_zero he
  · intro i hi
    simpa only [intCast, Int.cast_eq_zero] using hb.left i hi
  · intro j hj
    simpa only [intCast, Int.cast_eq_zero] using hb.right j hj
  · intro i hi
    simpa only [intCast, Int.cast_eq_zero] using hb.diagonal i hi

/-- Every actual edge receives an increment between minus one and one. -/
structure UnitBounded (e : GridIncrements ℤ) (n : ℕ) : Prop where
  vertical : ∀ j i, j ≤ i → i < n → -1 ≤ e.vertical j i ∧ e.vertical j i ≤ 1
  horizontal : ∀ j i, j < i → i ≤ n → -1 ≤ e.horizontal j i ∧ e.horizontal j i ≤ 1
  diagonal : ∀ j i, j ≤ i → i < n → -1 ≤ e.diagonal j i ∧ e.diagonal j i ≤ 1

theorem comparedIncrements_bounds {e : GridIncrements ℤ} (he : e.UnitBounded n)
    (r : RhombusIndex n) :
    (-1 ≤ (e.comparedIncrements r).1 ∧ (e.comparedIncrements r).1 ≤ 1) ∧
      (-1 ≤ (e.comparedIncrements r).2 ∧ (e.comparedIncrements r).2 ≤ 1) := by
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hin⟩))
  · have hj : (j : ℕ) < i := hji
    exact ⟨he.horizontal j (i + 1) (by omega) (by omega), he.horizontal j i hj i.isLt.le⟩
  · have hj : (j : ℕ) < i := hji
    exact ⟨he.horizontal j i hj i.isLt.le, he.horizontal (j + 1) (i + 1) (by omega) (by omega)⟩
  · have hj : (j : ℕ) ≤ i := hji
    have hi : (i : ℕ) + 2 ≤ n := hin
    exact ⟨he.vertical j i hj (by omega), he.vertical (j + 1) (i + 1) (by omega) (by omega)⟩

theorem intSlackChange_bounds {e : GridIncrements ℤ} (he : e.UnitBounded n) (r : RhombusIndex n) :
    -2 ≤ e.intSlackChange r ∧ e.intSlackChange r ≤ 2 := by
  have := e.comparedIncrements_bounds he r
  unfold intSlackChange
  omega

end QtSelection.LR.Hive.Saturation.GridIncrements

namespace QtSelection.LR.Hive.Fulton

open Saturation

variable {n : ℕ}

/-- An integer step along a closed direction is feasible precisely when
every updated slack is nonnegative. Its boundary is unchanged. -/
theorem exists_integer_step_iff {b : HiveBoundary n ℤ} (h : Hive.Fibre b) (e : GridIncrements ℤ)
    (he : e.Closed n) (hb : e.intCast.BoundaryZero n) (k : ℕ) :
    (∃ g : Hive.Fibre b, g.val.val = h.val.val + k • e.potential n) ↔
      ∀ r, 0 ≤ intRhombusSlack r h.val.val + (k : ℤ) * e.intSlackChange r := by
  have hSlack (r : RhombusIndex n) : intRhombusSlack r (h.val.val + k • e.potential n) =
      intRhombusSlack r h.val.val + (k : ℤ) * e.intSlackChange r := by
    rw [map_add, map_nsmul, e.intRhombusSlack_potential he, nsmul_eq_mul]
  constructor
  · rintro ⟨g, hg⟩ r
    rw [← hSlack, ← hg]
    exact (rhombusConcave_iff_nonneg_intRhombusSlack _).mp g.val.rhombusConcave r
  · intro hTest
    let f := h.val.val + k • e.potential n
    have hOrigin : f (Vertex.origin n) = 0 := by
      change h.val.val (Vertex.origin n) + k • e.potential n (Vertex.origin n) = 0
      rw [h.val.apply_origin, e.potential_origin, smul_zero, add_zero]
    have hConcave : RhombusConcave f := (rhombusConcave_iff_nonneg_intRhombusSlack _).mpr fun r ↦ by
      rw [hSlack]
      exact hTest r
    let g : Hive n ℤ := ⟨f, hOrigin, hConcave⟩
    have hBoundary : Hive.boundary g = b := by
      change Hive.boundaryMap (h.val.val + k • e.potential n) = b
      rw [map_add, map_nsmul, e.intPotential_boundaryMap_eq_zero he hb, smul_zero, add_zero]
      exact h.property
    exact ⟨⟨g, hBoundary⟩, rfl⟩

/-- For a direction whose slack loses at most two per rhombus, a unit
step checks only tight rhombi and those whose initial slack equals one. -/
theorem exists_integer_unit_step_iff {b : HiveBoundary n ℤ} (h : Hive.Fibre b)
    (e : GridIncrements ℤ) (he : e.Closed n) (hb : e.intCast.BoundaryZero n)
    (hLoss : ∀ r : RhombusIndex n, -2 ≤ e.intSlackChange r) :
    (∃ g : Hive.Fibre b, g.val.val = h.val.val + e.potential n) ↔
      (∀ r, intRhombusSlack r h.val.val = 0 → 0 ≤ e.intSlackChange r) ∧
      (∀ r, intRhombusSlack r h.val.val = 1 → -1 ≤ e.intSlackChange r) := by
  have hUnit := exists_integer_step_iff h e he hb 1
  simp only [one_nsmul, Nat.cast_one, one_mul] at hUnit
  rw [hUnit]
  constructor
  · intro hSlack
    exact ⟨fun r hr ↦ by have := hSlack r; omega, fun r hr ↦ by have := hSlack r; omega⟩
  · rintro ⟨hZero, hOne⟩ r
    have hBase := (rhombusConcave_iff_nonneg_intRhombusSlack _).mp h.val.rhombusConcave r
    rcases (show intRhombusSlack r h.val.val = 0 ∨ intRhombusSlack r h.val.val = 1 ∨
      2 ≤ intRhombusSlack r h.val.val by omega) with hr | hr | hr
    · simpa only [hr, zero_add] using hZero r hr
    · have := hOne r hr
      omega
    · have := hLoss r
      omega

/-- A nonzero closed edge assignment that passes the unit-step tests
produces a second integer hive with the same boundary. -/
theorem exists_second_integerHive_of_unit_step {b : HiveBoundary n ℤ} (h : Hive.Fibre b)
    (e : GridIncrements ℤ) (he : e.Closed n) (hb : e.intCast.BoundaryZero n)
    (hne : e.intCast.HasNonzeroEdge n) (hUnit : e.UnitBounded n)
    (hTight : ∀ r, intRhombusSlack r h.val.val = 0 → 0 ≤ e.intSlackChange r)
    (hOne : ∀ r, intRhombusSlack r h.val.val = 1 → -1 ≤ e.intSlackChange r) :
    ∃ g : Hive.Fibre b, g ≠ h ∧ g.val.val = h.val.val + e.potential n := by
  obtain ⟨g, hg⟩ := (exists_integer_unit_step_iff h e he hb
    (fun r ↦ (e.intSlackChange_bounds hUnit r).1)).mpr ⟨hTight, hOne⟩
  refine ⟨g, ?_, hg⟩
  rintro rfl
  have heq : e.potential n = 0 := add_left_cancel (hg.symm.trans (add_zero _).symm)
  apply e.intCast.potential_ne_zero_of_increment_ne_zero (GridIncrements.intCast_closed he) hne
  rw [← e.intCast_potential, heq]
  ext p
  simp

end QtSelection.LR.Hive.Fulton
