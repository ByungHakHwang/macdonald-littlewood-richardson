import QtSelection.Macdonald.Duality.Swap
import QtSelection.FirstOrder.HookProducts

/-!
# Exchanging parameters in the diagonal local ring

The exchange of `q,t` preserves the allowed denominators and acts trivially
on diagonal residues.
-/

noncomputable section

namespace QtSelection.Macdonald

open MvPolynomial FirstOrder

theorem polynomialResidue_swapPolynomial (p : QTPolynomial) :
    polynomialResidue (swapPolynomial p) = polynomialResidue p := by
  have h : polynomialResidue.comp swapPolynomial.toRingHom = polynomialResidue := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change polynomialResidue (swapPolynomial (C a)) = polynomialResidue (C a)
      rw [show swapPolynomial (C a) = C a from swapPolynomial.commutes a]
    · intro i
      change polynomialResidue (swapPolynomial (X i)) = polynomialResidue (X i)
      rw [swapPolynomial_X, polynomialResidue_X, polynomialResidue_X]
  exact RingHom.congr_fun h p

private theorem swapPolynomial_mem_denominators (p : diagonalDenominators) :
    swapPolynomial p.1 ∈ diagonalDenominators := by
  rw [mem_diagonalDenominators, polynomialResidue_swapPolynomial]
  exact (mem_diagonalDenominators p.1).mp p.2

/-- The parameter exchange preserves fractions regular along the diagonal. -/
def swapDiagonalParameters : DiagonalLocal →+* DiagonalLocal :=
  IsLocalization.lift (M := diagonalDenominators)
    (g := (algebraMap QTPolynomial DiagonalLocal).comp swapPolynomial.toRingHom)
    (fun p ↦ IsLocalization.map_units DiagonalLocal ⟨_, swapPolynomial_mem_denominators p⟩)

private theorem swapDiagonalParameters_algebraMap (p : QTPolynomial) :
    swapDiagonalParameters (algebraMap QTPolynomial DiagonalLocal p) =
      algebraMap QTPolynomial DiagonalLocal (swapPolynomial p) :=
  IsLocalization.lift_eq _ p

theorem residue_swapDiagonalParameters (p : DiagonalLocal) :
    residue (swapDiagonalParameters p) = residue p := by
  have h : residue.comp swapDiagonalParameters = residue := by
    apply IsLocalization.ringHom_ext diagonalDenominators
    apply RingHom.ext
    intro a
    change residue (swapDiagonalParameters (algebraMap QTPolynomial DiagonalLocal a)) =
      residue (algebraMap QTPolynomial DiagonalLocal a)
    rw [swapDiagonalParameters_algebraMap]
    change (jet (algebraMap QTPolynomial DiagonalLocal (swapPolynomial a))).fst =
      (jet (algebraMap QTPolynomial DiagonalLocal a)).fst
    rw [jet_algebraMap, jet_algebraMap]
    exact polynomialResidue_swapPolynomial a
  exact RingHom.congr_fun h p

theorem toParameterField_swapDiagonalParameters (p : DiagonalLocal) :
    toParameterField (swapDiagonalParameters p) = swapQTParameters (toParameterField p) := by
  have h : toParameterField.comp swapDiagonalParameters =
      swapQTParameters.toRingHom.comp toParameterField := by
    apply IsLocalization.ringHom_ext diagonalDenominators
    apply RingHom.ext
    intro a
    change toParameterField (swapDiagonalParameters (algebraMap QTPolynomial DiagonalLocal a)) =
      swapQTParameters (toParameterField (algebraMap QTPolynomial DiagonalLocal a))
    rw [swapDiagonalParameters_algebraMap, toParameterField, IsLocalization.lift_eq,
      IsLocalization.lift_eq, swapQTParameters_algebraMap]
  exact RingHom.congr_fun h p

end QtSelection.Macdonald
