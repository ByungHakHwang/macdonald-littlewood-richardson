import QtSelection.LR.Hive.Fulton.UnitStep
import QtSelection.LR.Hive.Saturation.Flatspace.EdgeAssignment
import QtSelection.LR.Hive.Saturation.Flatspace.SideLabels

/-!
# From signed integer side assignments to integer hive steps

The dual triangle graph supplies signed labels on actual grid edges. A
zero sum around each triangle makes those labels integrable. The resulting
integer increments use the same orientation convention as the real ones.
-/

namespace QtSelection.LR.Hive.Saturation.GridEdge

variable {n : ℕ}

/-- Integrable-coordinate representation of a signed integer function on
the actual grid edges. The diagonal carries the opposite sign. -/
def intCoordinateIncrements (φ : GridEdge n → ℤ) : GridIncrements ℤ where
  vertical j i := if h : j ≤ i ∧ i < n then
    φ (.vertical ⟨(⟨j, by omega⟩, ⟨i, h.2⟩), h.1⟩) else 0
  horizontal j i := if h : j < i ∧ i ≤ n then
    φ (.horizontal ⟨(⟨j, by omega⟩, ⟨i - 1, by omega⟩), by change j ≤ i - 1; omega⟩) else 0
  diagonal j i := if h : j ≤ i ∧ i < n then
    -φ (.diagonal ⟨(⟨j, by omega⟩, ⟨i, h.2⟩), h.1⟩) else 0

private theorem intCoordinateIncrements_vertical (φ : GridEdge n → ℤ) (j i : ℕ)
    (hji : j ≤ i) (hi : i < n) :
    (intCoordinateIncrements φ).vertical j i = φ (.vertical ⟨(⟨j, by omega⟩, ⟨i, hi⟩), hji⟩) := by
  exact dite_eq_left ⟨hji, hi⟩

private theorem intCoordinateIncrements_horizontal (φ : GridEdge n → ℤ) (j i : ℕ)
    (hji : j < i) (hi : i ≤ n) : (intCoordinateIncrements φ).horizontal j i =
      φ (.horizontal ⟨(⟨j, by omega⟩, ⟨i - 1, by omega⟩), by change j ≤ i - 1; omega⟩) := by
  exact dite_eq_left ⟨hji, hi⟩

private theorem intCoordinateIncrements_diagonal (φ : GridEdge n → ℤ) (j i : ℕ)
    (hji : j ≤ i) (hi : i < n) :
    (intCoordinateIncrements φ).diagonal j i = -φ (.diagonal ⟨(⟨j, by omega⟩, ⟨i, hi⟩), hji⟩) := by
  exact dite_eq_left ⟨hji, hi⟩

theorem intCast_intCoordinateIncrements (φ : GridEdge n → ℤ) :
    (intCoordinateIncrements φ).intCast = coordinateIncrements (fun e ↦ (φ e : ℝ)) := by
  unfold GridIncrements.intCast intCoordinateIncrements coordinateIncrements
  congr 1
  · funext j i
    by_cases h : j ≤ i ∧ i < n
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h, Int.cast_zero]
  · funext j i
    by_cases h : j < i ∧ i ≤ n
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h, Int.cast_zero]
  · funext j i
    by_cases h : j ≤ i ∧ i < n
    · simp only [dite_eq_left h, Int.cast_neg]
    · simp only [dite_eq_right h, Int.cast_zero]

theorem intCoordinateIncrements_closed (φ : GridEdge n → ℤ)
    (h : ∀ t : UnitTriangle n, (∑ d, φ (triangleSide t d)) = 0) :
    (intCoordinateIncrements φ).Closed n := by
  apply (GridIncrements.intCast_closed_iff _).mp
  rw [intCast_intCoordinateIncrements]
  apply coordinateIncrements_closed
  intro t
  exact_mod_cast h t

theorem intCoordinateIncrements_boundaryZero (φ : GridEdge n → ℤ)
    (h : ∀ e : GridEdge n, e.dualRhombus = none → φ e = 0) :
    (intCoordinateIncrements φ).intCast.BoundaryZero n := by
  rw [intCast_intCoordinateIncrements]
  exact coordinateIncrements_boundaryZero _ (fun e he ↦ by rw [h e he]; simp)

theorem intCoordinateIncrements_hasNonzeroEdge (φ : GridEdge n → ℤ) (e : GridEdge n)
    (h : φ e ≠ 0) : (intCoordinateIncrements φ).intCast.HasNonzeroEdge n := by
  rw [intCast_intCoordinateIncrements]
  exact coordinateIncrements_hasNonzeroEdge _ e (by exact_mod_cast h)

theorem intCoordinateIncrements_unitBounded (φ : GridEdge n → ℤ)
    (h : ∀ e : GridEdge n, -1 ≤ φ e ∧ φ e ≤ 1) : (intCoordinateIncrements φ).UnitBounded n := by
  constructor
  · intro j i hji hi
    rw [intCoordinateIncrements_vertical _ _ _ hji hi]
    exact h _
  · intro j i hji hi
    rw [intCoordinateIncrements_horizontal _ _ _ hji hi]
    exact h _
  · intro j i hji hi
    have hBounds := h (.diagonal ⟨(⟨j, by omega⟩, ⟨i, hi⟩), hji⟩)
    rw [intCoordinateIncrements_diagonal _ _ _ hji hi]
    omega

/-- The ordered parallel edges giving the positive and negative terms of
the slack change, in the native edge orientation convention. -/
def slackEdges (r : RhombusIndex n) : GridEdge n × GridEdge n :=
  let (t, u) := rhombusTriangles r
  match r with
  | .inl _ => (triangleSide t .horizontal, triangleSide u .horizontal)
  | .inr (.inl _) => (triangleSide u .horizontal, triangleSide t .horizontal)
  | .inr (.inr _) => (triangleSide t .vertical, triangleSide u .vertical)

theorem intCoordinateIncrements_compared (φ : GridEdge n → ℤ) (r : RhombusIndex n) :
    (intCoordinateIncrements φ).comparedIncrements r = (φ (slackEdges r).1, φ (slackEdges r).2) := by
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hin⟩))
  · have hj : (j : ℕ) < i := hji
    have hi := i.isLt
    simp only [GridIncrements.comparedIncrements, slackEdges, rhombusTriangles, triangleSide]
    rw [intCoordinateIncrements_horizontal _ _ _ (by omega) (by omega),
      intCoordinateIncrements_horizontal _ _ _ hj hi.le]
    simp only [Nat.succ_sub_one, Fin.eta]
  · have hj : (j : ℕ) < i := hji
    have hi := i.isLt
    simp only [GridIncrements.comparedIncrements, slackEdges, rhombusTriangles, triangleSide]
    rw [intCoordinateIncrements_horizontal _ _ _ hj hi.le,
      intCoordinateIncrements_horizontal _ _ _ (by omega) (by omega)]
    simp only [Nat.succ_sub_one, Fin.eta]
  · have hj : (j : ℕ) ≤ i := hji
    have hi : (i : ℕ) + 2 ≤ n := hin
    simp only [GridIncrements.comparedIncrements, slackEdges, rhombusTriangles, id_eq, triangleSide]
    rw [intCoordinateIncrements_vertical _ _ _ hj (by omega),
      intCoordinateIncrements_vertical _ _ _ (by omega) (by omega)]

/-- An integrated signed edge assignment changes a rhombus by the signed
difference of its two compared sides. -/
theorem intCoordinateIncrements_intSlackChange (φ : GridEdge n → ℤ) (r : RhombusIndex n) :
    (intCoordinateIncrements φ).intSlackChange r = φ (slackEdges r).1 - φ (slackEdges r).2 := by
  rw [GridIncrements.intSlackChange, intCoordinateIncrements_compared]

@[simp] theorem signedLabel_intCast (f : Vertex n → ℤ) (e : GridEdge n) :
    ((e.signedLabel f : ℤ) : ℝ) = e.signedLabel (fun p ↦ (f p : ℝ)) := by
  rcases e with (⟨⟨j, i⟩, h⟩ | ⟨⟨j, i⟩, h⟩ | ⟨⟨j, i⟩, h⟩) <;>
    simp [signedLabel]

theorem sum_signedLabel_triangleSide_int (f : Vertex n → ℤ) (t : UnitTriangle n) :
    ∑ d : EdgeOrientation, (triangleSide t d).signedLabel f = 0 := by
  have h := sum_signedLabel_triangleSide (fun p ↦ (f p : ℝ)) t
  simp only [← signedLabel_intCast] at h
  exact_mod_cast h

/-- Reading the native signed labels from the normalized potential recovers
the original edge assignment. -/
theorem signedLabel_intCoordinatePotential (φ : GridEdge n → ℤ)
    (h : (intCoordinateIncrements φ).Closed n) (e : GridEdge n) :
    e.signedLabel ((intCoordinateIncrements φ).potential n) = φ e := by
  let f := (intCoordinateIncrements φ).potential n
  have hf := (intCoordinateIncrements φ).potential_spec h
  rcases e with (⟨⟨j, i⟩, hji⟩ | ⟨⟨j, i⟩, hji⟩ | ⟨⟨j, i⟩, hji⟩)
  · have hj : (j : ℕ) ≤ i := hji
    change f (Vertex.chart n j (i + 1) (by omega) (by omega)) - f (Vertex.chart n j i hj i.isLt.le) = _
    rw [hf.vertical j i hj i.isLt]
    simp only [intCoordinateIncrements, dite_eq_left (And.intro hj i.isLt), Fin.eta]
  · have hj : (j : ℕ) ≤ i := hji
    have hj' : (j : ℕ) < (i : ℕ) + 1 := by omega
    have hi' : (i : ℕ) + 1 ≤ n := i.isLt
    change f (Vertex.chart n (j + 1) (i + 1) (by omega) (by omega)) -
      f (Vertex.chart n j (i + 1) hj'.le hi') = _
    rw [hf.horizontal j (i + 1) hj' hi']
    simp only [intCoordinateIncrements, dite_eq_left (And.intro hj' hi'), Nat.succ_sub_one, Fin.eta]
  · have hj : (j : ℕ) ≤ i := hji
    change f (Vertex.chart n j i hj i.isLt.le) -
      f (Vertex.chart n (j + 1) (i + 1) (by omega) (by omega)) = _
    rw [← neg_sub, hf.diagonal j i hj i.isLt]
    simp only [intCoordinateIncrements, dite_eq_left (And.intro hj i.isLt), Fin.eta, neg_neg]

end QtSelection.LR.Hive.Saturation.GridEdge
