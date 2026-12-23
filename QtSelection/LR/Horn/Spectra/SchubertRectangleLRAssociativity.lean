import QtSelection.LR.Horn.RankOnePieri

/-!
# Associativity of the Littlewood–Richardson coefficients in a rectangle

Associativity of Schur polynomial multiplication compares the two sums
over intermediate partitions. An intermediate diagram that contributes
is contained in the output, so the sums restrict to its rectangle.
-/

open MvPolynomial TauCeti YoungDiagram

namespace QtSelection.LR.Horn

private theorem schurProductExpansion {N d : ℕ} (A B : YoungDiagram)
    (h : d = A.card + B.card) :
    diagramSchurPoly N ℚ A * diagramSchurPoly N ℚ B =
      ∑ M : d.Partition, coefficient A B (ofPartition M) • diagramSchurPoly N ℚ (ofPartition M) := by
  subst d
  exact diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau (N := N) (R := ℚ) A B

private theorem schurTripleProductLeft {N : ℕ} (A B R : YoungDiagram) :
    (diagramSchurPoly N ℚ A * diagramSchurPoly N ℚ B) * diagramSchurPoly N ℚ R =
      ∑ C : (A.card + B.card + R.card).Partition,
        (∑ M : (A.card + B.card).Partition,
          coefficient A B (ofPartition M) * coefficient (ofPartition M) R (ofPartition C)) •
        diagramSchurPoly N ℚ (ofPartition C) := by
  rw [schurProductExpansion A B rfl, Finset.sum_mul]
  simp only [smul_mul_assoc]
  calc
    _ = ∑ M : (A.card + B.card).Partition, ∑ C : (A.card + B.card + R.card).Partition,
          (coefficient A B (ofPartition M) * coefficient (ofPartition M) R (ofPartition C)) •
            diagramSchurPoly N ℚ (ofPartition C) := by
      apply Finset.sum_congr rfl
      intro M _
      rw [schurProductExpansion (d := A.card + B.card + R.card) (ofPartition M) R
        (by rw [card_ofPartition])]
      simp only [Finset.smul_sum, smul_smul]
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_smul]

private theorem schurTripleProductRight {N : ℕ} (A B R : YoungDiagram) :
    diagramSchurPoly N ℚ A * (diagramSchurPoly N ℚ B * diagramSchurPoly N ℚ R) =
      ∑ C : (A.card + B.card + R.card).Partition,
        (∑ M : (B.card + R.card).Partition,
          coefficient B R (ofPartition M) * coefficient A (ofPartition M) (ofPartition C)) •
        diagramSchurPoly N ℚ (ofPartition C) := by
  rw [schurProductExpansion B R rfl, Finset.mul_sum]
  simp only [mul_smul_comm]
  calc
    _ = ∑ M : (B.card + R.card).Partition, ∑ C : (A.card + B.card + R.card).Partition,
          (coefficient B R (ofPartition M) * coefficient A (ofPartition M) (ofPartition C)) •
            diagramSchurPoly N ℚ (ofPartition C) := by
      apply Finset.sum_congr rfl
      intro M _
      rw [schurProductExpansion (d := A.card + B.card + R.card) A (ofPartition M)
        (by rw [card_ofPartition, Nat.add_assoc])]
      simp only [Finset.smul_sum, smul_smul]
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_smul]

private theorem coefficient_sum_assoc_partition (A B R C : YoungDiagram)
    (hC : C.card = A.card + B.card + R.card) :
    (∑ M : (A.card + B.card).Partition,
      coefficient A B (ofPartition M) * coefficient (ofPartition M) R C) =
    ∑ M : (B.card + R.card).Partition,
      coefficient B R (ofPartition M) * coefficient A (ofPartition M) C := by
  classical
  let d := A.card + B.card + R.card
  let N := Fintype.card (Fin d)
  let l (V : d.Partition) := ∑ M : (A.card + B.card).Partition,
    coefficient A B (ofPartition M) * coefficient (ofPartition M) R (ofPartition V)
  let r (V : d.Partition) := ∑ M : (B.card + R.card).Partition,
    coefficient B R (ofPartition M) * coefficient A (ofPartition M) (ofPartition V)
  have hPoly : (∑ V : d.Partition, l V • diagramSchurPoly N ℚ (ofPartition V)) =
      ∑ V : d.Partition, r V • diagramSchurPoly N ℚ (ofPartition V) := by
    rw [← schurTripleProductLeft A B R, ← schurTripleProductRight A B R, mul_assoc]
  have hRename := congrArg (rename (R := ℚ) (Fintype.equivFin (Fin d)).symm) hPoly
  simp only [map_sum, map_nsmul] at hRename
  have hLI : LinearIndependent ℚ (schurPoly (Fin d) ℚ : d.Partition → MvPolynomial (Fin d) ℚ) :=
    linearIndependent_schurPoly (by simp)
  have hCoeff : (fun V ↦ (l V : ℚ)) = fun V ↦ (r V : ℚ) :=
    hLI.fintypeLinearCombination_injective (by
      simpa only [Fintype.linearCombination_apply, Nat.cast_smul_eq_nsmul, schurPoly_eq_rename] using hRename)
  have he : l (C.toPartition hC) = r (C.toPartition hC) := by
    exact_mod_cast congrFun hCoeff (C.toPartition hC)
  simpa only [l, r, ofPartition_toPartition] using he

private abbrev RectangleDiagram (n p : ℕ) :=
  {D : YoungDiagram // D.colLen 0 ≤ p ∧ D.rowLen 0 ≤ n - p}

private theorem sum_rectangle_eq_sum_partition {n p d : ℕ} [Fintype (RectangleDiagram n p)]
    (f : YoungDiagram → ℕ) (hDegree : ∀ M, M.card ≠ d → f M = 0)
    (hBox : ∀ M, ¬(M.colLen 0 ≤ p ∧ M.rowLen 0 ≤ n - p) → f M = 0) :
    (∑ M : RectangleDiagram n p, f M.val) = ∑ M : d.Partition, f (ofPartition M) := by
  classical
  let U := {M : RectangleDiagram n p // M.val.card = d}
  let V := {M : d.Partition // (ofPartition M).colLen 0 ≤ p ∧ (ofPartition M).rowLen 0 ≤ n - p}
  let e : U ≃ V :=
    { toFun := fun M ↦ ⟨M.val.val.toPartition M.property, by
        rw [ofPartition_toPartition]
        exact M.val.property⟩
      invFun := fun M ↦ ⟨⟨ofPartition M.val, M.property⟩, card_ofPartition M.val⟩
      left_inv := fun M ↦ Subtype.ext (Subtype.ext (ofPartition_toPartition M.property))
      right_inv := fun M ↦ Subtype.ext toPartition_ofPartition }
  rw [← Fintype.sum_subtype_add_sum_subtype (fun M : RectangleDiagram n p ↦ M.val.card = d),
    ← Fintype.sum_subtype_add_sum_subtype
      (fun M : d.Partition ↦ (ofPartition M).colLen 0 ≤ p ∧ (ofPartition M).rowLen 0 ≤ n - p)]
  have h₀ : (∑ M : {M : RectangleDiagram n p // M.val.card ≠ d}, f M.val.val) = 0 :=
    Fintype.sum_eq_zero _ fun M ↦ hDegree _ M.property
  have h₁ : (∑ M : {M : d.Partition // ¬((ofPartition M).colLen 0 ≤ p ∧
      (ofPartition M).rowLen 0 ≤ n - p)}, f (ofPartition M.val)) = 0 :=
    Fintype.sum_eq_zero _ fun M ↦ hBox _ M.property
  rw [h₀, h₁, add_zero, add_zero]
  exact Fintype.sum_equiv e _ _ fun M ↦ by
    change f M.val.val = f (ofPartition (M.val.val.toPartition M.property))
    rw [ofPartition_toPartition]

/-- Restricting the intermediate diagrams to a rectangle preserves LR
associativity for every output in the rectangle. -/
theorem coefficient_sum_assoc_rectangle {n p : ℕ}
    [Fintype {D : YoungDiagram // D.colLen 0 ≤ p ∧ D.rowLen 0 ≤ n - p}]
    (A B R : YoungDiagram) (C : {D : YoungDiagram // D.colLen 0 ≤ p ∧ D.rowLen 0 ≤ n - p}) :
    (∑ M : {D : YoungDiagram // D.colLen 0 ≤ p ∧ D.rowLen 0 ≤ n - p},
      coefficient A B M.val * coefficient M.val R C.val) =
    ∑ M : {D : YoungDiagram // D.colLen 0 ≤ p ∧ D.rowLen 0 ≤ n - p},
      coefficient B R M.val * coefficient A M.val C.val := by
  classical
  have hBox {M : YoungDiagram} (h : ¬(M.colLen 0 ≤ p ∧ M.rowLen 0 ≤ n - p)) : ¬ M ≤ C.val := by
    intro hSub
    exact h ⟨(QtSelection.colLen_mono hSub 0).trans C.property.1,
      (QtSelection.rowLen_mono hSub 0).trans C.property.2⟩
  rw [sum_rectangle_eq_sum_partition (d := A.card + B.card)
      (fun M ↦ coefficient A B M * coefficient M R C.val)
      (fun M h ↦ by rw [coefficient_eq_zero_of_card_ne h, zero_mul])
      (fun M h ↦ by rw [coefficient_eq_zero_of_not_le (hBox h), mul_zero]),
    sum_rectangle_eq_sum_partition (d := B.card + R.card)
      (fun M ↦ coefficient B R M * coefficient A M C.val)
      (fun M h ↦ by rw [coefficient_eq_zero_of_card_ne h, zero_mul])
      (fun M h ↦ by rw [coefficient_comm A M C.val, coefficient_eq_zero_of_not_le (hBox h), mul_zero])]
  by_cases hC : C.val.card = A.card + B.card + R.card
  · exact coefficient_sum_assoc_partition A B R C.val hC
  have hL : (∑ M : (A.card + B.card).Partition,
      coefficient A B (ofPartition M) * coefficient (ofPartition M) R C.val) = 0 := by
    refine Fintype.sum_eq_zero _ fun M ↦ ?_
    rw [coefficient_eq_zero_of_card_ne (lam := ofPartition M) (mu := R) (nu := C.val)
      (by simpa only [card_ofPartition] using hC), mul_zero]
  have hR : (∑ M : (B.card + R.card).Partition,
      coefficient B R (ofPartition M) * coefficient A (ofPartition M) C.val) = 0 := by
    refine Fintype.sum_eq_zero _ fun M ↦ ?_
    rw [coefficient_eq_zero_of_card_ne (lam := A) (mu := ofPartition M) (nu := C.val)
      (by simpa only [card_ofPartition, ← Nat.add_assoc] using hC), mul_zero]
  rw [hL, hR]

end QtSelection.LR.Horn
