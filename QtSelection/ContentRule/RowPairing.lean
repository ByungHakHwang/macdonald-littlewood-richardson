import QtSelection.ContentRule.Walks

/-!
# The form `E` of two labellings of the triangle

The form `E` of the boundary rows of two labellings of the triangle is a sum of local terms at
the lattice points. To prove this, we extend the labellings to a square grid such that all
densities are given by the same formulas. The local terms are discrete divergences, and they
vanish on the other half of the square. So their sum is a sum over the four sides of the
square. Three of them give the terms of `E` for the three diagrams, and the fourth gives zero.

If the products of the root coordinates of two labellings are computed by the straight strands
and the fluxes, then `E` is the sum of these products minus the number of crossings of straight
strands, counted with density.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset QtSelection.LR QtSelection.LR.Hive QtSelection.LR.Hive.Measure
  QtSelection.LR.Hive.Saturation

section Rows

variable {N : ℕ} {K : Type*} [CommRing K]

/-- The entry of a row vector at the predecessor of a row, or zero if there is none. -/
def rowBefore (w : Role × Fin N → K) : Role × Fin N → K
  | (.output, i) => if h : i.val + 1 < N then w (.output, ⟨i + 1, h⟩) else 0
  | (r, i) => if i.val = 0 then w (.output, i) else w (r, ⟨i - 1, by omega⟩)

private theorem precedes_output {i : ℕ} {q : Position} :
    Precedes q (.output, i) ↔ q.1 = .output ∧ i < q.2 := by
  obtain ⟨r, j⟩ := q
  cases r <;> simp [Precedes]

private theorem precedes_input {r : Role} (hr : r ≠ .output) {i : ℕ} {q : Position} :
    Precedes q (r, i) ↔ q.1 = .output ∨ q.1 = r ∧ q.2 < i := by
  obtain ⟨r', j⟩ := q
  cases r <;> cases r' <;> simp_all [Precedes]

private theorem isPredecessor_output (i : Fin N) (q : Role × Fin N) :
    IsPredecessor rowPosition q (.output, i) ↔ q.1 = .output ∧ q.2.val = i + 1 := by
  obtain ⟨r, j⟩ := q
  simp only [IsPredecessor, rowPosition, precedes_output, Prod.forall]
  constructor
  · rintro ⟨⟨rfl, h⟩, h'⟩
    refine ⟨rfl, ?_⟩
    have := h' .output ⟨i + 1, by omega⟩ ⟨rfl, Nat.lt_succ_self _⟩
    simp only [precedes_output, true_and] at this
    omega
  · rintro ⟨rfl, h⟩
    refine ⟨⟨rfl, by omega⟩, ?_⟩
    rintro _ k ⟨rfl, hk⟩
    simp only [precedes_output, true_and]
    omega

private theorem isPredecessor_input {r : Role} (hr : r ≠ .output) (i : Fin N)
    (q : Role × Fin N) : IsPredecessor rowPosition q (r, i) ↔
      if i.val = 0 then q = (.output, i) else q.1 = r ∧ q.2.val = i - 1 := by
  obtain ⟨r', j⟩ := q
  simp only [IsPredecessor, rowPosition, precedes_input hr, Prod.forall]
  split_ifs with hi
  · constructor
    · rintro ⟨h, h'⟩
      obtain rfl : r' = .output := h.resolve_right (by simp [hi])
      have := h' .output i (.inl rfl)
      simp only [precedes_output, true_and, hi] at this
      exact Prod.ext rfl (Fin.ext (by simp only; omega))
    · rintro ⟨⟩
      refine ⟨.inl rfl, fun r' k hk ↦ ?_⟩
      obtain rfl : r' = .output := hk.resolve_right (by omega)
      simp [precedes_output, hi]
  · constructor
    · rintro ⟨h, h'⟩
      have := h' r ⟨i - 1, by omega⟩ (.inr ⟨rfl, by simp only; omega⟩)
      simp only [precedes_input hr, not_or, not_and] at this
      obtain ⟨rfl, h⟩ := h.resolve_left this.1
      have := this.2 rfl
      exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, h⟩
      refine ⟨.inr ⟨rfl, by omega⟩, ?_⟩
      rintro r' k (rfl | ⟨rfl, hk⟩)
      · simp [precedes_output, hr]
      · simp only [precedes_input hr, hr, true_and, false_or]
        omega

/-- The form `E` of two row vectors. -/
theorem rowForm_rowPosition (v w : Role × Fin N → K) :
    rowForm rowPosition K v w = ∑ p, v p * (w p - rowBefore w p) := by
  have h (p : Role × Fin N) :
      ∑ q, (if IsPredecessor rowPosition q p then w q else 0) = rowBefore w p := by
    have hu (q₀ : Role × Fin N) (h : ∀ q, IsPredecessor rowPosition q p ↔ q = q₀) :
        ∑ q, (if IsPredecessor rowPosition q p then w q else 0) = w q₀ := by simp [h]
    obtain ⟨r, i⟩ := p
    by_cases hr : r = .output
    · subst hr
      by_cases hi : i.val + 1 < N
      · rw [hu (.output, ⟨i + 1, hi⟩) fun q ↦ by
          rw [isPredecessor_output, Prod.ext_iff, Fin.ext_iff]]
        simp [rowBefore, hi]
      · rw [sum_eq_zero fun q _ ↦ ite_eq_right (by rw [isPredecessor_output]; omega)]
        simp [rowBefore, hi]
    · have hb : rowBefore w (r, i) =
          if i.val = 0 then w (.output, i) else w (r, ⟨i - 1, by omega⟩) := by
        cases r <;> first | rfl | exact absurd rfl hr
      rw [hb]
      split_ifs with hi
      · exact hu _ fun q ↦ by rw [isPredecessor_input hr, ite_eq_left hi]
      · exact hu _ fun q ↦ by
          rw [isPredecessor_input hr, ite_eq_right hi, Prod.ext_iff, Fin.ext_iff]
  simp only [← h]
  simp [rowForm, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, sub_mul]

end Rows

section Grid

/-- The incoming density at a point of the square grid in the direction `vertical`. -/
private def gridV (F : ℕ → ℕ → ℝ) (j i : ℕ) : ℝ :=
  F (j + 1) (i + 1) - F j i - F (j + 2) (i + 1) + F (j + 1) i

/-- The incoming density in the direction `horizontal`. -/
private def gridH (F : ℕ → ℕ → ℝ) (j i : ℕ) : ℝ :=
  F (j + 1) (i + 1) - F j i - F (j + 1) (i + 2) + F j (i + 1)

/-- The incoming density in the direction `diagonal`. -/
private def gridD (F : ℕ → ℕ → ℝ) (j i : ℕ) : ℝ :=
  F (j + 2) (i + 2) - F (j + 2) (i + 1) - F (j + 1) (i + 2) + F (j + 1) (i + 1)

/-- The outgoing minus the incoming density. -/
private def gridFlux (F : ℕ → ℕ → ℝ) (j i : ℕ) : ℝ := gridV F j (i + 1) - gridV F j i

/-- The local term at a point of the square grid. -/
private def gridTerm (F G : ℕ → ℕ → ℝ) (j i : ℕ) : ℝ :=
  gridFlux F j i * gridFlux G j i -
    (gridV F j i * gridH G j i + gridH F j i * gridD G j i + gridD F j i * gridV G j i)

/-- The first component of the vector field with divergence `gridTerm`. -/
private def gridP (F G : ℕ → ℕ → ℝ) (j i : ℕ) : ℝ :=
  (F (j + 1) (i + 1) - F j (i + 1)) * gridH G j i + (F j (i + 1) - F j i) *
    ((G (j + 1) (i + 1) - G (j + 1) i) - (G (j + 1) (i + 2) - G (j + 1) (i + 1)))

/-- The second component of the vector field with divergence `gridTerm`. -/
private def gridQ (F G : ℕ → ℕ → ℝ) (j i : ℕ) : ℝ :=
  (F (j + 1) (i + 1) - F (j + 1) i) *
    (G (j + 2) (i + 1) - G (j + 2) i - G (j + 1) (i + 1) + G (j + 1) i) -
    (F (j + 2) (i + 1) - F (j + 1) (i + 1)) * gridV G j i

private theorem gridTerm_eq (F G : ℕ → ℕ → ℝ) (j i : ℕ) : gridTerm F G j i =
    (gridP F G (j + 1) i - gridP F G j i) + (gridQ F G j (i + 1) - gridQ F G j i) := by
  simp only [gridTerm, gridP, gridQ, gridFlux, gridV, gridH, gridD]
  ring

private theorem sum_gridTerm (F G : ℕ → ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range m, ∑ i ∈ range m, gridTerm F G j i =
      ∑ i ∈ range m, (gridP F G m i - gridP F G 0 i) +
        ∑ j ∈ range m, (gridQ F G j m - gridQ F G j 0) := by
  simp only [gridTerm_eq, sum_add_distrib, sum_range_sub (gridQ F G _)]
  rw [sum_comm, sum_congr rfl fun i _ ↦ sum_range_sub (gridP F G · i) m]

end Grid

section Labels

variable {n : ℕ}

/-- The value of a labelling at the closest point of the triangle in a row or column. -/
private def clamp (f : Vertex n → ℝ) (j i : ℕ) : ℝ :=
  valueAt f (min j (min i n)) (min i n)

/-- The extension of a labelling, with both coordinates shifted by one. The first row and column
are chosen such that the densities on the sides are given by the general formulas. -/
private def extend (f : Vertex n → ℝ) : ℕ → ℕ → ℝ
  | 0, i => clamp f 0 i - outputPart f 1
  | _ + 1, 0 => clamp f 0 0 - outputPart f 1
  | j + 1, i + 1 => clamp f j i

private theorem clamp_of_le (f : Vertex n → ℝ) {j i : ℕ} (hj : j ≤ i) (hi : i ≤ n) :
    clamp f j i = valueAt f j i := by
  rw [clamp, min_eq_left hi, min_eq_left hj]

private theorem extend_column (f : Vertex n → ℝ) {j i : ℕ} (h : i ≤ j + 1) :
    extend f (j + 2) i = extend f (j + 1) i := by
  cases i with
  | zero => rfl
  | succ i => simp only [extend, clamp]; congr 1; omega

private theorem extend_last (f : Vertex n → ℝ) (i : ℕ) :
    extend f (n + 2) i = extend f (n + 1) i := by
  cases i with
  | zero => rfl
  | succ i => simp only [extend, clamp]; congr 1; omega

private theorem extend_row (f : Vertex n → ℝ) (j : ℕ) {i : ℕ} (h : n ≤ i) :
    extend f j (i + 2) = extend f j (i + 1) := by
  have h' (k : ℕ) : n ≤ i + k := h.trans (Nat.le_add_right ..)
  cases j <;> simp only [extend, clamp, min_eq_right h, min_eq_right (h' _)]

private theorem weight_vertical (f : Vertex n → ℝ) (p : Vertex n) :
    weight f p (false, .vertical) = gridV (extend f) p.val.1 p.val.2 := by
  obtain ⟨⟨⟨j, hj⟩, ⟨i, hi⟩⟩, h⟩ := p
  replace h : j ≤ i := h
  rcases h.eq_or_lt with rfl | hji
  · have : weight f ⟨(⟨j, hj⟩, ⟨j, hi⟩), h⟩ (false, .vertical) = 0 := by
      simp [weight, LatticeDensities.vertexHalfEdgeWeight, vertexHalfEdgeIndex]
    rw [this, gridV, extend_column f le_rfl]
    cases j with
    | zero => simp [extend]
    | succ j => rw [extend_column f le_rfl]; ring
  · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have : weight f ⟨(⟨j, hj⟩, ⟨i + 1, hi⟩), h⟩ (false, .vertical) = verticalDensity f j i := by
      simp [weight, LatticeDensities.vertexHalfEdgeWeight, vertexHalfEdgeIndex, hji]; rfl
    cases j with
    | zero =>
      simp (disch := omega) only [this, gridV, extend, clamp_of_le]
      simp [verticalDensity, show i < n by omega]; ring
    | succ j =>
      simp (disch := omega) only [this, gridV, extend, clamp_of_le]
      simp [verticalDensity, verticalSlack, show i < n by omega, show j + 1 ≤ i by omega]; ring

private theorem weight_horizontal (f : Vertex n → ℝ) (p : Vertex n) :
    weight f p (false, .horizontal) = gridH (extend f) p.val.1 p.val.2 := by
  obtain ⟨⟨⟨j, hj⟩, ⟨i, hi⟩⟩, h⟩ := p
  replace h : j ≤ i := h
  cases j with
  | zero =>
    have : weight f ⟨(⟨0, hj⟩, ⟨i, hi⟩), h⟩ (false, .horizontal) = 0 := by
      simp [weight, LatticeDensities.vertexHalfEdgeWeight, vertexHalfEdgeIndex]
    rw [this, gridH]
    simp only [extend]
    ring
  | succ j =>
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have : weight f ⟨(⟨j + 1, hj⟩, ⟨i + 1, hi⟩), h⟩ (false, .horizontal) =
        horizontalDensity f j (i + 1) := by
      simp [weight, LatticeDensities.vertexHalfEdgeWeight, vertexHalfEdgeIndex]; rfl
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with hn | hn
    · subst hn
      rw [this, gridH, extend_row f _ le_rfl]
      simp (disch := omega) only [extend, clamp_of_le]
      simp [horizontalDensity, show j < i + 1 by omega]; ring
    · simp (disch := omega) only [this, gridH, extend, clamp_of_le]
      simp [horizontalDensity, horizontalSlack, hn.ne, hn.le, show j < i + 1 by omega]; ring

private theorem weight_diagonal (f : Vertex n → ℝ) (p : Vertex n) :
    weight f p (false, .diagonal) = gridD (extend f) p.val.1 p.val.2 := by
  obtain ⟨⟨⟨j, hj⟩, ⟨i, hi⟩⟩, h⟩ := p
  replace h : j ≤ i := h
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hn
  · have : weight f ⟨(⟨j, hj⟩, ⟨i, hi⟩), h⟩ (false, .diagonal) = 0 := by
      simp [weight, LatticeDensities.vertexHalfEdgeWeight, vertexHalfEdgeIndex]
    rw [this, gridD, extend_row f _ le_rfl, extend_row f _ le_rfl]
    ring
  · have : weight f ⟨(⟨j, hj⟩, ⟨i, hi⟩), h⟩ (false, .diagonal) = diagonalDensity f j i := by
      simp [weight, LatticeDensities.vertexHalfEdgeWeight, vertexHalfEdgeIndex, hn]; rfl
    rcases h.eq_or_lt with rfl | hji
    · rw [this, gridD, extend_column f le_rfl]
      simp (disch := omega) only [extend, clamp_of_le]
      simp [diagonalDensity, hn]; ring
    · simp (disch := omega) only [this, gridD, extend, clamp_of_le]
      simp [diagonalDensity, diagonalSlack, hn, hji.le, hji.ne]; ring

/-- The outgoing minus the incoming density does not depend on the direction. -/
theorem weight_sub_weight (f : Vertex n → ℝ) (p : Vertex n) (d : EdgeOrientation) :
    weight f p (true, d) - weight f p (false, d) = flux f p :=
  LatticeDensities.vertexHalfEdgeWeight_balanced (LatticeDensities.supported_fromLabels f)
    (LatticeDensities.balanced_fromLabels f) p d .vertical

private theorem flux_eq (f : Vertex n → ℝ) (p : Vertex n) :
    flux f p = gridFlux (extend f) p.val.1 p.val.2 := by
  obtain ⟨⟨⟨j, hj⟩, ⟨i, hi⟩⟩, h⟩ := p
  have hle : j ≤ i := h
  rw [flux, weight_vertical, gridFlux]
  congr 1
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hn
  · have : weight f ⟨(⟨j, hj⟩, ⟨i, hi⟩), h⟩ (true, .vertical) = rightRay f j := by
      simp [weight, LatticeDensities.vertexHalfEdgeWeight, vertexHalfEdgeIndex]; rfl
    rw [this, gridV, extend_row f _ le_rfl, extend_row f _ le_rfl]
    have hc : extend f (j + 2) (i + 1) = valueAt f j i + rightPart f (j + 1) := by
      rcases hle.eq_or_lt with rfl | hji
      · rw [extend_column f le_rfl]
        simp (disch := omega) only [extend, clamp_of_le]
        simp [rightPart]
      · simp (disch := omega) only [extend, clamp_of_le]
        simp [rightPart, hji]
    rw [hc]
    cases j with
    | zero =>
      have : clamp f 0 (i + 1) = valueAt f 0 i := by simp [clamp]
      simp (disch := omega) only [extend, clamp_of_le, this]
      simp [rightRay]; ring
    | succ j =>
      simp (disch := omega) only [extend, clamp_of_le]
      simp [rightRay, rightPart, Nat.lt_of_succ_le hle]; ring
  · have := weight_vertical f (Vertex.chart n j (i + 1) (by omega) (by omega))
    rw [Vertex.chart] at this
    rw [← this]
    simp [weight, LatticeDensities.vertexHalfEdgeWeight, vertexHalfEdgeIndex, hn,
      Nat.lt_succ_of_le h]

private theorem sum_vertex (φ : ℕ → ℕ → ℝ) (h : ∀ j i, i < j → i ≤ n → φ j i = 0) :
    ∑ p : Vertex n, φ p.val.1 p.val.2 = ∑ j ∈ range (n + 1), ∑ i ∈ range (n + 1), φ j i := by
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ∑ i ∈ range (n + 1), φ j i)]
  simp only [← Fin.sum_univ_eq_sum_range (φ _)]
  rw [← Fintype.sum_prod_type', ← sum_filter_of_ne (p := fun p : Fin (n + 1) × Fin (n + 1) ↦
    p.1 ≤ p.2) fun p _ hp ↦ not_lt.mp fun hlt ↦ hp (h _ _ hlt (by omega))]
  exact (sum_subtype _ (by simp) fun p : Fin (n + 1) × Fin (n + 1) ↦ φ p.1 p.2).symm

private theorem gridTerm_eq_zero (f g : Vertex n → ℝ) {j i : ℕ} (h : i < j) :
    gridTerm (extend f) (extend g) j i = 0 := by
  have hV (f : Vertex n → ℝ) : gridV (extend f) j i = 0 := by
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp (disch := omega) only [gridV, extend_column]
    ring
  have hD (f : Vertex n → ℝ) : gridD (extend f) j i = 0 := by
    simp (disch := omega) only [gridD, extend_column]
    ring
  have hs (f : Vertex n → ℝ) : gridV (extend f) j (i + 1) = 0 := by
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp (disch := omega) only [gridV, extend_column]
    ring
  simp [gridTerm, gridFlux, hV, hD, hs]

private theorem sum_orientation (φ : EdgeOrientation → ℝ) :
    ∑ d, φ d = φ .vertical + φ .horizontal + φ .diagonal := by
  have : (univ : Finset EdgeOrientation) = {.vertical, .horizontal, .diagonal} := rfl
  rw [this, sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

private theorem sum_local (f g : Vertex n → ℝ) :
    ∑ p, (flux f p * flux g p - ∑ d, weight f p (false, d) * weight g p (false, d.ccw)) =
      ∑ i ∈ range (n + 1), (gridP (extend f) (extend g) (n + 1) i -
        gridP (extend f) (extend g) 0 i) + ∑ j ∈ range (n + 1),
          (gridQ (extend f) (extend g) j (n + 1) - gridQ (extend f) (extend g) j 0) := by
  rw [← sum_gridTerm, ← sum_vertex _ fun j i h _ ↦ gridTerm_eq_zero f g h]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_orientation]
  simp only [EdgeOrientation.ccw, weight_vertical, weight_horizontal, weight_diagonal, flux_eq,
    gridTerm]

/-- The entry of the boundary rows of a labelling, or zero if the row does not exist. -/
private def row (f : Vertex n → ℝ) : Role → ℕ → ℝ
  | .left, i => extend f 0 (i + 1) - extend f 0 i
  | .right, i => extend f (i + 2) (n + 2) - extend f (i + 1) (n + 2)
  | .output, i => extend f (n + 1) (i + 2) - extend f (n + 1) (i + 1)

private theorem labelRows_eq (f : Vertex n → ℝ) (p : Role × Fin n) :
    labelRows f p = row f p.1 p.2 := by
  obtain ⟨r, i, hi⟩ := p
  cases r
  · simp (disch := omega) [labelRows, row, extend, clamp_of_le, valueAt_chart]
  · rw [row, extend_row f _ le_rfl, extend_row f _ le_rfl]
    simp (disch := omega) [labelRows, extend, clamp_of_le, valueAt_chart]
  · simp (disch := omega) [labelRows, row, extend, clamp, valueAt_chart]

private theorem labelRows_output_zero (g : Vertex n → ℝ) (h : 0 < n) :
    labelRows g (.output, ⟨0, h⟩) = outputPart g 1 := by
  simp (disch := omega) [labelRows, outputPart, valueAt_chart, Nat.succ_le_of_lt h]

private theorem term_left (f g : Vertex n → ℝ) (i : Fin n) :
    labelRows f (.left, i) * (labelRows g (.left, i) - rowBefore (labelRows g) (.left, i)) =
      -gridP (extend f) (extend g) 0 i := by
  obtain ⟨i, hi⟩ := i
  have h : rowBefore (labelRows g) (.left, ⟨i, hi⟩) = extend g 1 (i + 1) - extend g 1 i := by
    cases i with
    | zero => simp [rowBefore, labelRows_output_zero, extend]
    | succ i => simp [rowBefore, labelRows_eq, row, extend]
  rw [h, labelRows_eq, labelRows_eq, row, row, gridP, gridH]
  simp only [extend]
  ring

private theorem term_right (f g : Vertex n → ℝ) (i : Fin n) :
    labelRows f (.right, i) * (labelRows g (.right, i) - rowBefore (labelRows g) (.right, i)) =
      gridQ (extend f) (extend g) i (n + 1) := by
  obtain ⟨i, hi⟩ := i
  have h : rowBefore (labelRows g) (.right, ⟨i, hi⟩) =
      extend g (i + 1) (n + 1) - extend g i (n + 1) := by
    cases i with
    | zero => simp [rowBefore, labelRows_output_zero, extend, clamp]
    | succ i => simp [rowBefore, labelRows_eq, row, extend_row]
  rw [h, labelRows_eq, labelRows_eq, row, row, gridQ, gridV]
  simp only [extend_row _ _ le_rfl]
  ring

private theorem term_output (f g : Vertex n → ℝ) (i : Fin n) :
    labelRows f (.output, i) * (labelRows g (.output, i) - rowBefore (labelRows g) (.output, i)) =
      gridP (extend f) (extend g) (n + 1) (i + 1) := by
  obtain ⟨i, hi⟩ := i
  have h : rowBefore (labelRows g) (.output, ⟨i, hi⟩) =
      extend g (n + 1) (i + 3) - extend g (n + 1) (i + 2) := by
    by_cases h : i + 1 < n
    · simp [rowBefore, labelRows_eq, row, h]
    · simp [rowBefore, h, extend_row g (n + 1) (i := i + 1) (by omega)]
  rw [h, labelRows_eq, labelRows_eq, row, row, gridP, gridH]
  simp only [extend_last]
  ring

/-- The form `E` of the boundary rows of two labellings is a sum of local terms at the lattice
points. The values at the origin are not relevant. -/
theorem rowForm_labelRows_eq (f g : Vertex n → ℝ) :
    rowForm (rowPosition (N := n)) ℝ (labelRows f) (labelRows g) =
      ∑ p, (flux f p * flux g p - ∑ d, weight f p (false, d) * weight g p (false, d.ccw)) := by
  have hP : gridP (extend f) (extend g) (n + 1) 0 = 0 := by
    simp only [gridP, extend_last]
    cases n <;> simp [extend, clamp, outputPart]
  have hP' : gridP (extend f) (extend g) 0 n = 0 := by
    simp [gridP, gridH, extend, clamp]
  have hQ (j : ℕ) : gridQ (extend f) (extend g) j 0 = 0 := by
    simp [gridQ, extend, clamp]
  have hQ' : gridQ (extend f) (extend g) n (n + 1) = 0 := by
    simp [gridQ, extend_last, extend_row]
  have hR : (univ : Finset Role) = {.left, .right, .output} := rfl
  rw [sum_local, rowForm_rowPosition, Fintype.sum_prod_type, hR, sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  simp only [term_left, term_right, term_output, hQ, sub_zero, sum_sub_distrib, sum_neg_distrib]
  rw [sum_range_succ', hP, sum_range_succ (gridP _ _ 0), hP',
    sum_range_succ (gridQ _ _ · (n + 1)), hQ', ← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range (gridQ _ _ · (n + 1))]
  ring

/-- The form `E` of the boundaries of two labellings, computed at the lattice points. -/
theorem rowForm_labelRows (f g : Vertex n → ℝ) (_hf : f (Vertex.origin n) = 0)
    (_hg : g (Vertex.origin n) = 0) :
    rowForm (rowPosition (N := n)) ℝ (labelRows f) (labelRows g) =
      ∑ p, (flux f p * flux g p - ∑ d, weight f p (false, d) * weight g p (false, d.ccw)) :=
  rowForm_labelRows_eq f g

private theorem weight_eq_through (f : Vertex n → ℝ) (p : Vertex n) (d : EdgeOrientation) :
    weight f p (false, d) = through f p d + max (-flux f p) 0 := by
  rw [through, ← weight_sub_weight f p d]
  rcases le_total (weight f p (true, d)) (weight f p (false, d)) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

/-- The form `E` in terms of the crossings of straight strands. The hypothesis is the equation
`sum_mul` of the root coordinates, where `S` is the sum of the products of the coordinates. -/
theorem rowForm_labelRows_eq_sub {f g : Vertex n → ℝ} {S : ℝ}
    (hS : S = ∑ p, (flux f p * flux g p + ∑ d, (through f p d * through g p d -
      weight f p (false, d) * weight g p (false, d)))) :
    rowForm (rowPosition (N := n)) ℝ (labelRows f) (labelRows g) =
      S - ∑ p, ∑ d, through f p d * through g p d.ccw := by
  rw [rowForm_labelRows_eq, hS, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [sum_orientation, EdgeOrientation.ccw, weight_eq_through]
  ring

end Labels

end QtSelection.ContentRule
