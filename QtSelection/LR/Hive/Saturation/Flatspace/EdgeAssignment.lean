import QtSelection.LR.Hive.Saturation.Flatspace.GridEdges
import QtSelection.LR.Hive.Saturation.Flatspace.CycleDirection

/-!
# Signed edge assignments and native coordinate increments

The first two families of edges are oriented along increasing coordinates.
The diagonal family is oriented in the reverse direction, so the sum of
the three signed edge assignments around a unit triangle vanishes exactly
when the coordinate increments satisfy its triangle closure identity.
-/

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ}

theorem EdgeOrientation.sum_three {R : Type*} [AddCommMonoid R] (x : EdgeOrientation → R) :
    (∑ d, x d) = x .vertical + x .horizontal + x .diagonal := by
  change (∑ d ∈ ({.vertical, .horizontal, .diagonal} : Finset EdgeOrientation), x d) = _
  simp [add_assoc]

/-- Turn a signed function of actual edges into coordinate increments. -/
noncomputable def GridEdge.coordinateIncrements (φ : GridEdge n → ℝ) : GridIncrements ℝ where
  vertical j i := if h : j ≤ i ∧ i < n then
    φ (.vertical ⟨(⟨j, by omega⟩, ⟨i, h.2⟩), h.1⟩) else 0
  horizontal j i := if h : j < i ∧ i ≤ n then
    φ (.horizontal ⟨(⟨j, by omega⟩, ⟨i - 1, by omega⟩), by change j ≤ i - 1; omega⟩) else 0
  diagonal j i := if h : j ≤ i ∧ i < n then
    -φ (.diagonal ⟨(⟨j, by omega⟩, ⟨i, h.2⟩), h.1⟩) else 0

@[simp] theorem GridEdge.coordinateIncrements_vertical (φ : GridEdge n → ℝ)
    (j i : ℕ) (hji : j ≤ i) (hi : i < n) :
    (coordinateIncrements φ).vertical j i = φ (.vertical ⟨(⟨j, by omega⟩, ⟨i, hi⟩), hji⟩) := by
  unfold coordinateIncrements
  exact dite_eq_left ⟨hji, hi⟩

@[simp] theorem GridEdge.coordinateIncrements_horizontal (φ : GridEdge n → ℝ)
    (j i : ℕ) (hji : j < i) (hi : i ≤ n) : (coordinateIncrements φ).horizontal j i =
      φ (.horizontal ⟨(⟨j, by omega⟩, ⟨i - 1, by omega⟩), by change j ≤ i - 1; omega⟩) := by
  unfold coordinateIncrements
  exact dite_eq_left ⟨hji, hi⟩

@[simp] theorem GridEdge.coordinateIncrements_diagonal (φ : GridEdge n → ℝ)
    (j i : ℕ) (hji : j ≤ i) (hi : i < n) :
    (coordinateIncrements φ).diagonal j i = -φ (.diagonal ⟨(⟨j, by omega⟩, ⟨i, hi⟩), hji⟩) := by
  unfold coordinateIncrements
  exact dite_eq_left ⟨hji, hi⟩

/-- Triangle sums give precisely the two closure conditions for integration. -/
theorem GridEdge.coordinateIncrements_closed (φ : GridEdge n → ℝ)
    (h : ∀ t : UnitTriangle n, (∑ d, φ (triangleSide t d)) = 0) :
    (coordinateIncrements φ).Closed n := by
  constructor
  · intro j i hji hi
    let t : UnitTriangle n := .inl ⟨(⟨j, by omega⟩, ⟨i, hi⟩), hji⟩
    have hSum := h t
    rw [EdgeOrientation.sum_three] at hSum
    rw [coordinateIncrements_diagonal _ _ _ hji hi, coordinateIncrements_vertical _ _ _ hji hi,
      coordinateIncrements_horizontal _ _ _ (by omega) (by omega)]
    simp only [Nat.add_sub_cancel]
    simp only [t, triangleSide] at hSum
    linarith only [hSum]
  · intro j i hji hi
    let t : UnitTriangle n := .inr ⟨(⟨j, by omega⟩, ⟨i, hi⟩), hji⟩
    have hSum := h t
    rw [EdgeOrientation.sum_three] at hSum
    rw [coordinateIncrements_diagonal _ _ _ hji.le hi, coordinateIncrements_horizontal _ _ _ hji hi.le,
      coordinateIncrements_vertical _ _ _ (by omega) hi]
    simp only [t, triangleSide] at hSum
    linarith only [hSum]

/-- A nonzero signed edge gives nonzero native increments. -/
theorem GridEdge.coordinateIncrements_hasNonzeroEdge (φ : GridEdge n → ℝ) (e : GridEdge n)
    (h : φ e ≠ 0) : (coordinateIncrements φ).HasNonzeroEdge n := by
  rcases e with ⟨⟨j, i⟩, hji⟩ | ⟨⟨j, i⟩, hji⟩ | ⟨⟨j, i⟩, hji⟩
  · exact Or.inl ⟨j, i, hji, i.isLt, fun he ↦ h
      ((coordinateIncrements_vertical φ j i hji i.isLt).symm.trans he)⟩
  · right
    left
    refine ⟨j, (i : ℕ) + 1, Nat.lt_succ_of_le hji, i.isLt, ?_⟩
    rw [coordinateIncrements_horizontal _ _ _ (Nat.lt_succ_of_le hji) i.isLt]
    simpa only [Nat.succ_sub_one, Fin.eta] using h
  · exact Or.inr (Or.inr ⟨j, i, hji, i.isLt, fun he ↦ h (neg_eq_zero.mp
      ((coordinateIncrements_diagonal φ j i hji i.isLt).symm.trans he))⟩)

/-- Vanishing on every boundary grid edge gives zero native boundary increments. -/
theorem GridEdge.coordinateIncrements_boundaryZero (φ : GridEdge n → ℝ)
    (h : ∀ e : GridEdge n, e.dualRhombus = none → φ e = 0) :
    (coordinateIncrements φ).BoundaryZero n := by
  constructor
  · intro i hi
    rw [coordinateIncrements_vertical _ _ _ (Nat.zero_le _) hi]
    apply h
    simp [dualRhombus]
  · intro j hj
    rw [coordinateIncrements_horizontal _ _ _ hj le_rfl]
    apply h
    have hn : ¬ (n - 1) + 2 ≤ n := by omega
    simp [dualRhombus, hn]
  · intro i hi
    rw [coordinateIncrements_diagonal _ _ _ le_rfl hi, neg_eq_zero]
    apply h
    simp [dualRhombus]

/-- Equality of signed assignments on opposite perimeter sides gives the
native opposite-side equality of a rhombus. -/
theorem GridEdge.coordinateIncrements_opposite (φ : GridEdge n → ℝ) (r : RhombusIndex n)
    (h : ∀ d, d ≠ (ofRhombus r).orientation →
      φ (triangleSide (rhombusTriangles r).1 d) = φ (triangleSide (rhombusTriangles r).2 d)) :
    (coordinateIncrements φ).OppositeIncrementsEq r := by
  rcases r with (⟨⟨j,i⟩,hji⟩ | (⟨⟨j,i⟩,hji⟩ | ⟨⟨⟨j,i⟩,hji⟩,hin⟩))
  · change (coordinateIncrements φ).horizontal j ((i : ℕ) + 1) = (coordinateIncrements φ).horizontal j i
    rw [coordinateIncrements_horizontal _ _ _ (Nat.lt_succ_of_le hji.le) i.isLt,
      coordinateIncrements_horizontal _ _ _ hji i.isLt.le]
    simpa only [rhombusTriangles, triangleSide, Nat.succ_sub_one, Fin.eta] using
      h .horizontal (by simp [ofRhombus, orientation])
  · have hj : (j : ℕ) < (i : ℕ) := hji
    change (coordinateIncrements φ).horizontal j i =
      (coordinateIncrements φ).horizontal ((j : ℕ) + 1) ((i : ℕ) + 1)
    rw [coordinateIncrements_horizontal _ _ _ hj i.isLt.le,
      coordinateIncrements_horizontal _ _ _ (by omega) i.isLt]
    simpa only [rhombusTriangles, triangleSide, Nat.succ_sub_one, Fin.eta] using
      (h .horizontal (by simp [ofRhombus, orientation])).symm
  · have hj : (j : ℕ) ≤ (i : ℕ) := hji
    have hN : (i : ℕ) + 2 ≤ n := hin
    change (coordinateIncrements φ).vertical j i =
      (coordinateIncrements φ).vertical ((j : ℕ) + 1) ((i : ℕ) + 1)
    rw [coordinateIncrements_vertical _ _ _ hj (by omega),
      coordinateIncrements_vertical _ _ _ (by omega) (by omega)]
    simpa only [rhombusTriangles, id_eq, triangleSide] using
      h .vertical (by simp [ofRhombus, orientation])

end QtSelection.LR.Hive.Saturation
