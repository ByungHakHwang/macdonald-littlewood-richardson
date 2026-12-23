import QtSelection.Geometry.RowPolynomial.TangentDivisibility
import PartitionDivision.TauCeti.Combinatorics.Young.Diagram

/-!
# The bound on the number of output rows

The Horn index sets containing every row give a divisibility by the product
of all input rows. Comparing degrees shows that no positive output row can
lie beyond the sum of the two input heights.
-/

namespace QtSelection.Geometry.RowPolynomials

variable {R : Type*} [CommRing R]

/-- The degree of a product of rows is the sum of the individual row degrees. -/
theorem natDegree_rowProduct {height : ℕ} (rows : RowPolynomials R height) (s : Finset ℕ) :
    (rows.rowProduct s).natDegree = ∑ i ∈ s, (rows.polynomial i).natDegree := by
  rw [rowProduct, Polynomial.natDegree_prod_of_monic s rows.polynomial fun i _ ↦ rows.monic i]

variable [Nontrivial R]

/-- A divisibility between products of monic rows bounds the sum of their degrees. -/
theorem sum_natDegree_le_of_rowProduct_dvd {r₁ r₂ r₃ : ℕ}
    (left : RowPolynomials R r₁) (right : RowPolynomials R r₂) (output : RowPolynomials R r₃)
    {I J H : Finset ℕ} (hDiv : left.rowProduct I * right.rowProduct J ∣ output.rowProduct H) :
    (∑ i ∈ I, (left.polynomial i).natDegree) + (∑ j ∈ J, (right.polynomial j).natDegree) ≤
      ∑ k ∈ H, (output.polynomial k).natDegree := by
  have h := ((left.rowProduct_monic I).mul (right.rowProduct_monic J)).natDegree_le_of_dvd
    (output.rowProduct_monic H).ne_zero hDiv
  simpa only [(left.rowProduct_monic I).natDegree_mul (right.rowProduct_monic J),
    natDegree_rowProduct] using h

/-- The divisibility for the full row sets forces the bound on the output
height. This applies at arbitrary row-polynomial points, whose degrees
give the three Ferrers diagrams. -/
theorem output_colLen_le_of_total_row_dvd
    (L M N : YoungDiagram) (hSize : N.card = L.card + M.card)
    (left : RowPolynomials R (L.colLen 0)) (right : RowPolynomials R (M.colLen 0))
    (output : RowPolynomials R (N.colLen 0))
    (hL : ∀ i, (left.polynomial i).natDegree = L.rowLen i)
    (hM : ∀ i, (right.polynomial i).natDegree = M.rowLen i)
    (hN : ∀ i, (output.polynomial i).natDegree = N.rowLen i)
    (hDiv : left.rowProduct (Finset.range (L.colLen 0)) *
      right.rowProduct (Finset.range (M.colLen 0)) ∣
        output.rowProduct (Finset.range (L.colLen 0 + M.colLen 0))) :
    N.colLen 0 ≤ L.colLen 0 + M.colLen 0 := by
  let s := L.colLen 0 + M.colLen 0
  let H := Finset.range s
  have hDeg := sum_natDegree_le_of_rowProduct_dvd left right output hDiv
  simp only [hL, hM, hN] at hDeg
  change (∑ i ∈ Finset.range (L.colLen 0), L.rowLen i) +
    (∑ j ∈ Finset.range (M.colLen 0), M.rowLen j) ≤ ∑ k ∈ H, N.rowLen k at hDeg
  rw [← L.card_eq_sum_range_rowLen le_rfl, ← M.card_eq_sum_range_rowLen le_rfl, ← hSize] at hDeg
  by_contra! h
  have hs : s < N.colLen 0 := h
  have hRow : 0 < N.rowLen s :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hs)
  have hSum :
      (∑ i ∈ H, N.rowLen i) < ∑ i ∈ Finset.range (N.colLen 0), N.rowLen i :=
    Finset.sum_lt_sum_of_subset (Finset.range_mono hs.le) (Finset.mem_range.mpr hs)
      (by simp [H]) hRow (fun i _ _ ↦ Nat.zero_le (N.rowLen i))
  rw [← N.card_eq_sum_range_rowLen le_rfl] at hSum
  exact (not_lt_of_ge hDeg) hSum

end QtSelection.Geometry.RowPolynomials
