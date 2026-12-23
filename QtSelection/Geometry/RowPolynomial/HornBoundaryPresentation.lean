import QtSelection.Geometry.RowPolynomial.CornerHornConstraints

/-!
# The finite Horn inequalities and trace equation on padded row boundaries
-/

namespace QtSelection.Geometry.RowPolynomials

open QtSelection.LR.Horn

variable (r₁ r₂ n : ℕ)

/-- An index of the finite halfspace presentation of the padded two-block
Horn conditions. A separate copy of the full test imposes the reverse trace
inequality, and the input padding has upper and lower bounds zero. -/
abbrev HornBoundaryIndex :=
  (Role × Fin n) ⊕ (Role × {ij : Fin n × Fin n // ij.2.val = ij.1.val + 1}) ⊕
    ({i : Fin n // r₁ ≤ i.val} ⊕ {i : Fin n // r₂ ≤ i.val}) ⊕ HornRowTest r₁ r₂ ⊕ Unit

variable {r₁ r₂ n}

/-- The row constraint belonging to an index of the padded Horn presentation. -/
def hornBoundaryConstraint (h : r₁ + r₂ ≤ n) : HornBoundaryIndex r₁ r₂ n → BoundaryConstraint n
  | .inl (r, i) => .nonnegative r i
  | .inr (.inl (r, ⟨(i, j), hij⟩)) => .weakDecrease r i j hij
  | .inr (.inr (.inl (.inl i))) => .nonnegative .left i.val
  | .inr (.inr (.inl (.inr i))) => .nonnegative .right i.val
  | .inr (.inr (.inr (.inl t))) => t.boundaryConstraint h
  | .inr (.inr (.inr (.inr _))) => (HornRowTest.full r₁ r₂).boundaryConstraint h

/-- Negate the constraint when it is the upper bound on a padded row or
the reverse trace inequality. -/
def hornBoundaryFlip : HornBoundaryIndex r₁ r₂ n → Bool
  | .inl _ | .inr (.inl _) | .inr (.inr (.inr (.inl _))) => false
  | .inr (.inr (.inl _)) | .inr (.inr (.inr (.inr _))) => true

/-- Every selected row sum in the padded Horn presentation is a two-block
row test, including the reversed full test. -/
theorem hornBoundaryConstraint_isHornConstraint (h : r₁ + r₂ ≤ n)
    (i : HornBoundaryIndex r₁ r₂ n) : (hornBoundaryConstraint h i).IsHornConstraint r₁ r₂ := by
  rcases i with ⟨r, i⟩ | ⟨r, ⟨i, j⟩, hij⟩ | (i | i) | t | u
  · trivial
  · trivial
  · trivial
  · trivial
  · exact t.boundaryConstraint_isHornConstraint h
  · exact (HornRowTest.full r₁ r₂).boundaryConstraint_isHornConstraint h

open QtSelection.LR (HiveBoundary)

theorem HornRowTest.toLinearMap_boundaryConstraint (t : HornRowTest r₁ r₂) (h : r₁ + r₂ ≤ n)
    (v : HiveBoundary n ℝ) :
    (t.boundaryConstraint h).toLinearMap v =
      (∑ k ∈ t.output, boundaryRow .output (Fin.castLE h k) v) -
        ((∑ i ∈ t.left, boundaryRow .left (Fin.castLE ((Nat.le_add_right r₁ r₂).trans h) i) v) +
          ∑ j ∈ t.right, boundaryRow .right (Fin.castLE ((Nat.le_add_left r₂ r₁).trans h) j) v) := by
  simp only [HornRowTest.boundaryConstraint, BoundaryConstraint.toLinearMap, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.sum_apply, Finset.sum_map, Fin.castLEEmb_apply]

/-- The degree boundary of an affine graph row triple satisfies the
explicit finite padded Horn presentation, by monic degree comparison. -/
theorem monomialBoundary_mem_hornHalfspace_of_row_divisibilities
    {R : Type*} [CommRing R] [Nontrivial R] (T : DiagramTriple)
    (hSize : T.output.card = T.left.card + T.right.card)
    (h : T.left.colLen 0 + T.right.colLen 0 ≤ n)
    (l : RowPolynomials R (T.left.colLen 0)) (r : RowPolynomials R (T.right.colLen 0))
    (o : RowPolynomials R (T.output.colLen 0))
    (hL : ∀ i, (l.polynomial i).natDegree = T.left.rowLen i)
    (hR : ∀ i, (r.polynomial i).natDegree = T.right.rowLen i)
    (hO : ∀ i, (o.polynomial i).natDegree = T.output.rowLen i)
    (hD : AffineHornRowDivisibilities l r o) :
    monomialBoundary n T ∈ LR.Cone.halfspaceCone (fun i ↦
      (hornBoundaryConstraint h i).toSignedMap (hornBoundaryFlip i)) := by
  have hOut := output_colLen_le_of_affine_horn_row_dvd T.left T.right T.output hSize
    l r o hL hR hO hD
  intro i
  rcases i with ⟨role, i⟩ | ⟨role, ⟨i, j⟩, hij⟩ | (i | j) | t | u
  · change 0 ≤ boundaryRow role i (monomialBoundary n T)
    rw [boundaryRow_monomialBoundary]
    exact Nat.cast_nonneg _
  · change 0 ≤ boundaryRow role i (monomialBoundary n T) - boundaryRow role j (monomialBoundary n T)
    rw [sub_nonneg, boundaryRow_monomialBoundary, boundaryRow_monomialBoundary]
    have hij' : j.val = i.val + 1 := hij
    exact_mod_cast (T.diagram role).rowLen_anti i j (by omega)
  · change 0 ≤ -(boundaryRow .left i.val (monomialBoundary n T))
    rw [boundaryRow_monomialBoundary, DiagramTriple.diagram_left,
      rowLen_eq_zero_of_height _ i.prop, Nat.cast_zero, neg_zero]
  · change 0 ≤ -(boundaryRow .right j.val (monomialBoundary n T))
    rw [boundaryRow_monomialBoundary, DiagramTriple.diagram_right,
      rowLen_eq_zero_of_height _ j.prop, Nat.cast_zero, neg_zero]
  · change 0 ≤ (t.boundaryConstraint h).toLinearMap (monomialBoundary n T)
    rw [t.toLinearMap_boundaryConstraint]
    simp only [boundaryRow_monomialBoundary, DiagramTriple.diagram_left, DiagramTriple.diagram_right,
      DiagramTriple.diagram_output, Fin.val_castLE, sub_nonneg]
    have hDiv := hD t.left t.right t.output t.card_eq t.coefficient_pos
    have hDeg := sum_natDegree_le_of_rowProduct_dvd l r o hDiv
    simp only [hL, hR, hO, Finset.sum_map, Fin.valEmbedding_apply] at hDeg
    exact_mod_cast hDeg
  · change 0 ≤ -((HornRowTest.full _ _).boundaryConstraint h).toLinearMap (monomialBoundary n T)
    rw [HornRowTest.toLinearMap_boundaryConstraint]
    simp only [HornRowTest.full, boundaryRow_monomialBoundary, DiagramTriple.diagram_left,
      DiagramTriple.diagram_right, DiagramTriple.diagram_output, Fin.val_castLE]
    rw [sum_diagram_rowLen_eq_card T.left le_rfl, sum_diagram_rowLen_eq_card T.right le_rfl,
      sum_diagram_rowLen_eq_card T.output hOut, hSize, Nat.cast_add, sub_self, neg_zero]

end QtSelection.Geometry.RowPolynomials
