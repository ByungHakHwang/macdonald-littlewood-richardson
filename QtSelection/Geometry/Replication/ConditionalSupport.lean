import QtSelection.Geometry.Character.MonomialMatchingMacdonaldTrace
import QtSelection.Geometry.Character.QTComplexEmbedding
import QtSelection.Geometry.RowPolynomial.MonomialGraphRowSupport
import QtSelection.Jack.AlphaOneStructure
import QtSelection.Macdonald.EmptyInput

/-!
# Macdonald and Jack support from the graph membership criterion
-/

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas Replication HamiltonianFlow LR.Horn QtSelection.Macdonald


variable (hFlat : ∀ n (hn : 0 < n), Flat (isospectralToHilbert ℂ hn))
variable (hSocle : punctualOrderedFiberSocleOne ℂ) (hCone : ∀ p q, RessayreSufficiency p q)

include hFlat hSocle hCone in
private theorem lrCoefficient_pos_of_stableStructureCoeff_ne_zero_positive
    (D E L : YoungDiagram) (hn : 0 < D.card) (hm : 0 < E.card) (hSize : L.card = D.card + E.card)
    (hCoeff : stableStructureCoeff D E L ≠ 0) : 0 < LR.coefficient D E L := by
  let : Flat (isospectralToHilbert ℂ hn) := hFlat _ hn
  let : Flat (isospectralToHilbert ℂ hm) := hFlat _ hm
  let hsum := Nat.add_pos_left hn E.card
  let : Flat (isospectralToHilbert ℂ hsum) := hFlat _ hsum
  let T : DiagramTriple := ⟨D, E, L⟩
  let hSizes : GraphDiagramSizes T.diagram D.card E.card := ⟨rfl, rfl, hSize⟩
  obtain ⟨z, hz⟩ := exists_graphMonomialPointLift_of_stableStructureCoeff_ne_zero
    ℂ D E L rfl rfl hSize hn hm qtComplexEmbedding hSocle hCoeff
  exact coefficient_pos_of_monomialGraphPoint T.diagram hn hm hSizes hSocle (hCone _ _) z hz

include hFlat hSocle hCone in
/-- Under the graph hypotheses, the stable Macdonald coefficient is nonzero
exactly when its classical Littlewood–Richardson coefficient is positive. -/
theorem stableStructureCoeff_ne_zero_iff_lrCoefficient_pos
    (D E L : YoungDiagram) : stableStructureCoeff D E L ≠ 0 ↔ 0 < LR.coefficient D E L := by
  classical
  refine ⟨?_, stableStructureCoeff_ne_zero_of_lrCoefficient_pos D E L⟩
  intro hCoeff
  have hSize : L.card = D.card + E.card := by
    by_contra h
    exact hCoeff (stableStructureCoeff_eq_zero_of_card_ne D E L h)
  by_cases hn : 0 < D.card
  · by_cases hm : 0 < E.card
    · exact lrCoefficient_pos_of_stableStructureCoeff_ne_zero_positive hFlat hSocle hCone D E L hn hm hSize hCoeff
    · have hE := eq_bot_of_card_eq_zero (Nat.eq_zero_of_not_pos hm)
      subst E
      rw [stableStructureCoeff_bot_right] at hCoeff
      rw [← (ite_ne_right_iff.mp hCoeff).1, LR.coefficient_bot_right, ite_eq_left rfl]
      exact Nat.one_pos
  · have hD := eq_bot_of_card_eq_zero (Nat.eq_zero_of_not_pos hn)
    subst D
    rw [← eq_of_stableStructureCoeff_bot_left_ne_zero hCoeff,
      LR.coefficient_bot_left, ite_eq_left rfl]
    exact Nat.one_pos

include hFlat hSocle hCone in
/-- Under the same graph hypotheses, nonvanishing over the Jack parameter
field is equivalent to positivity of the classical coefficient. -/
theorem stableJackStructureCoeff_ne_zero_iff_lrCoefficient_pos
    (D E L : YoungDiagram) : Jack.stableJackStructureCoeff D E L ≠ 0 ↔ 0 < LR.coefficient D E L := by
  apply Jack.stableJackStructureCoeff_ne_zero_iff_lrCoefficient_pos_of_macdonald_support
  intro hZero
  by_contra hCoeff
  have hPos := (stableStructureCoeff_ne_zero_iff_lrCoefficient_pos hFlat hSocle hCone D E L).mp hCoeff
  omega

end QtSelection.Geometry.Character
