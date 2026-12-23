import QtSelection.Geometry.RowPolynomial.RowOutputBound
import QtSelection.Geometry.RowPolynomial.HornLocalShape

/-!
# Littlewood--Richardson positivity from affine row divisibilities

The full selected sets bound the output height. Each remaining divisibility
then gives the corresponding inequality of the bounded-length Horn
criterion by comparing the degrees of monic polynomials.
-/

namespace QtSelection.Geometry.RowPolynomials

open QtSelection.LR.Horn

variable {R : Type*} [CommRing R]

/-- The selected-row Horn relations with the output allowed to have an
arbitrary number of rows. -/
def AffineHornRowDivisibilities {r₁ r₂ h : ℕ}
    (left : RowPolynomials R r₁) (right : RowPolynomials R r₂) (output : RowPolynomials R h) : Prop :=
  ∀ (I : Finset (Fin r₁)) (J : Finset (Fin r₂)) (H : Finset (Fin (r₁ + r₂))),
    H.card = I.card + J.card → 0 < LR.coefficient (pi I) (pi J) (pi H) →
    left.rowProduct (I.map Fin.valEmbedding) * right.rowProduct (J.map Fin.valEmbedding) ∣
      output.rowProduct (H.map Fin.valEmbedding)

section Nontrivial

variable [Nontrivial R]

omit [CommRing R] [Nontrivial R] in
private theorem full_horn_test {r₁ r₂ : ℕ} :
    0 < LR.coefficient (pi (Finset.univ : Finset (Fin r₁)))
      (pi (Finset.univ : Finset (Fin r₂))) (pi (Finset.univ : Finset (Fin (r₁ + r₂)))) := by
  rw [pi_univ, pi_univ, pi_univ, LR.coefficient_bot_left, ite_eq_left rfl]
  exact Nat.zero_lt_one

/-- The full Horn test bounds the output height before the spectral criterion
is invoked. -/
theorem output_colLen_le_of_affine_horn_row_dvd
    (L M N : YoungDiagram) (hSize : N.card = L.card + M.card)
    (left : RowPolynomials R (L.colLen 0)) (right : RowPolynomials R (M.colLen 0))
    (output : RowPolynomials R (N.colLen 0))
    (hL : ∀ i, (left.polynomial i).natDegree = L.rowLen i)
    (hM : ∀ i, (right.polynomial i).natDegree = M.rowLen i)
    (hN : ∀ i, (output.polynomial i).natDegree = N.rowLen i)
    (hDiv : AffineHornRowDivisibilities left right output) :
    N.colLen 0 ≤ L.colLen 0 + M.colLen 0 := by
  have hFull := hDiv Finset.univ Finset.univ Finset.univ (by simp) full_horn_test
  simp only [Fin.map_valEmbedding_univ, Nat.Iio_eq_range] at hFull
  exact output_colLen_le_of_total_row_dvd L M N hSize left right output hL hM hN hFull

/-- The full Horn test divides two monic polynomials of equal degree, so it
is the equality of the total row products. -/
theorem total_rowProduct_eq_of_affine_horn_row_dvd
    (L M N : YoungDiagram) (hSize : N.card = L.card + M.card)
    (left : RowPolynomials R (L.colLen 0)) (right : RowPolynomials R (M.colLen 0))
    (output : RowPolynomials R (N.colLen 0))
    (hL : ∀ i, (left.polynomial i).natDegree = L.rowLen i)
    (hM : ∀ i, (right.polynomial i).natDegree = M.rowLen i)
    (hN : ∀ i, (output.polynomial i).natDegree = N.rowLen i)
    (hDiv : AffineHornRowDivisibilities left right output) :
    left.rowProduct (Finset.range (L.colLen 0)) * right.rowProduct (Finset.range (M.colLen 0)) =
      output.rowProduct (Finset.range (N.colLen 0)) := by
  have hBound :=
    output_colLen_le_of_affine_horn_row_dvd L M N hSize left right output hL hM hN hDiv
  have hFull := hDiv Finset.univ Finset.univ Finset.univ (by simp) full_horn_test
  simp only [Fin.map_valEmbedding_univ, Nat.Iio_eq_range] at hFull
  have hTail : output.rowProduct (Finset.range (L.colLen 0 + M.colLen 0)) =
      output.rowProduct (Finset.range (N.colLen 0)) := by
    unfold rowProduct
    symm
    apply Finset.prod_subset (Finset.range_mono hBound)
    intro i _ hi
    exact output.tail_eq_one i (Nat.le_of_not_gt fun hlt ↦ hi (Finset.mem_range.mpr hlt))
  rw [hTail] at hFull
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    ((left.rowProduct_monic _).mul (right.rowProduct_monic _)) (output.rowProduct_monic _) hFull
  rw [(left.rowProduct_monic _).natDegree_mul (right.rowProduct_monic _), natDegree_rowProduct,
    natDegree_rowProduct, natDegree_rowProduct]
  simp only [hL, hM, hN]
  rw [← L.card_eq_sum_range_rowLen le_rfl, ← M.card_eq_sum_range_rowLen le_rfl,
    ← N.card_eq_sum_range_rowLen le_rfl, hSize]

/-- Actual row degrees satisfying the Horn divisibilities have positive LR
coefficient, under bounded-length Horn sufficiency. -/
theorem coefficient_pos_of_affine_horn_row_dvd
    (L M N : YoungDiagram) (hSize : N.card = L.card + M.card)
    (hCone : RessayreSufficiency (L.colLen 0) (M.colLen 0))
    (left : RowPolynomials R (L.colLen 0)) (right : RowPolynomials R (M.colLen 0))
    (output : RowPolynomials R (N.colLen 0))
    (hL : ∀ i, (left.polynomial i).natDegree = L.rowLen i)
    (hM : ∀ i, (right.polynomial i).natDegree = M.rowLen i)
    (hN : ∀ i, (output.polynomial i).natDegree = N.rowLen i)
    (hDiv : AffineHornRowDivisibilities left right output) :
    0 < LR.coefficient L M N := by
  have hBound :=
    output_colLen_le_of_affine_horn_row_dvd L M N hSize left right output hL hM hN hDiv
  apply coefficient_pos_of_twoBlockInequalities hCone le_rfl le_rfl hBound
  · unfold TraceCondition diagramSpectrum
    rw [sum_diagram_rowLen_eq_card L le_rfl, sum_diagram_rowLen_eq_card M le_rfl,
      sum_diagram_rowLen_eq_card N hBound, hSize, Nat.cast_add]
  · intro I J H hCard hCoeff
    have h := sum_natDegree_le_of_rowProduct_dvd left right output (hDiv I J H hCard hCoeff)
    simp only [hL, hM, hN, Finset.sum_map, Fin.valEmbedding_apply] at h
    unfold diagramSpectrum
    exact_mod_cast h

end Nontrivial

private def padOutputRows {h k : ℕ} (rows : RowPolynomials R h) (hle : h ≤ k) :
    RowPolynomials R k where
  polynomial := rows.polynomial
  monic := rows.monic
  adjacent_dvd := rows.adjacent_dvd
  tail_eq_one i hi := rows.tail_eq_one i (hle.trans hi)

private theorem rowProduct_range_padOutputRows {h k : ℕ} (rows : RowPolynomials R h)
    (hle : h ≤ k) :
    (padOutputRows rows hle).rowProduct (Finset.range k) = rows.rowProduct (Finset.range h) := by
  unfold rowProduct
  apply Eq.symm
  apply Finset.prod_subset (Finset.range_mono hle)
  intro i _ hi
  exact rows.tail_eq_one i (Nat.le_of_not_gt (fun hlt ↦ hi (Finset.mem_range.mpr hlt)))

variable [IsDomain R]

private theorem localShape_padOutputRows {h k : ℕ} (rows : RowPolynomials R h)
    (hle : h ≤ k) (z : R) : (padOutputRows rows hle).localShape z = rows.localShape z := by
  apply YoungDiagram.rowLen_injective
  funext i
  rw [rowLen_localShape, rowLen_localShape]
  rfl

/-- Every centre of an affine graph row triple has positive LR coefficient
once the Horn row divisibilities are supplied. -/
theorem coefficient_pos_localShape_of_affine_horn_row_dvd
    (L M N : YoungDiagram) (hSize : N.card = L.card + M.card)
    (hCone : RessayreSufficiency (L.colLen 0) (M.colLen 0))
    (left : RowPolynomials R (L.colLen 0)) (right : RowPolynomials R (M.colLen 0))
    (output : RowPolynomials R (N.colLen 0))
    (hL : ∀ i, (left.polynomial i).natDegree = L.rowLen i)
    (hM : ∀ i, (right.polynomial i).natDegree = M.rowLen i)
    (hN : ∀ i, (output.polynomial i).natDegree = N.rowLen i)
    (hDiv : AffineHornRowDivisibilities left right output)
    (z : R) : 0 < LR.coefficient (left.localShape z) (right.localShape z) (output.localShape z) := by
  have hBound :=
    output_colLen_le_of_affine_horn_row_dvd L M N hSize left right output hL hM hN hDiv
  have hTotal :=
    total_rowProduct_eq_of_affine_horn_row_dvd L M N hSize left right output hL hM hN hDiv
  let out := padOutputRows output hBound
  have hOut (v : Finset ℕ) : out.rowProduct v = output.rowProduct v := rfl
  have hDiv' : HornRowDivisibilities left right out := by
    intro I J H hCard hc
    rw [hOut]
    exact hDiv I J H hCard hc
  have hTotal' : left.rowProduct (Finset.range (L.colLen 0)) *
      right.rowProduct (Finset.range (M.colLen 0)) =
        out.rowProduct (Finset.range (L.colLen 0 + M.colLen 0)) :=
    hTotal.trans (rowProduct_range_padOutputRows output hBound).symm
  have hc := coefficient_pos_localShape_of_hornDivisibilities left right out
    hCone hTotal' hDiv' z
  rwa [localShape_padOutputRows] at hc

end QtSelection.Geometry.RowPolynomials
