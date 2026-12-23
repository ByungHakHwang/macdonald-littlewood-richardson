import QtSelection.Geometry.Punctual.TranslationCycle
import QtSelection.Geometry.Replication.NamedPlane
import QtSelection.Geometry.RowPolynomial.Shifted

/-!
# Horizontal translation of the plane row family
-/

noncomputable section

namespace QtSelection.Geometry.RowPolynomials

open QuadraticChart (Plane PlaneVar)
open Replication MonomialChart.Atlas

universe u

variable (K : Type u) [Field K]

private def horizontalRowGenerator (a : K) (μ : YoungDiagram) (i : ℕ) : Plane (R := K) :=
  (MvPolynomial.X .x - MvPolynomial.C a) ^ μ.rowLen i * MvPolynomial.X .y ^ i

private theorem namedIdeal_atCentre_eq_span (a : K) (μ : YoungDiagram) :
    (atCentre K a μ).namedIdeal = Ideal.span (Set.range (horizontalRowGenerator K a μ)) := by
  let e := (planeEquiv K).symm.trans (namedPlaneEquiv K)
  have hX : e (Polynomial.C Polynomial.X) = MvPolynomial.X .x := by
    rw [← planeEquiv_X_zero]
    simp only [e, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, namedPlaneEquiv_X_zero]
  have hY : e Polynomial.X = MvPolynomial.X .y := by
    rw [← planeEquiv_X_one]
    simp only [e, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, namedPlaneEquiv_X_one]
  have hC : e (Polynomial.C (Polynomial.C a)) = MvPolynomial.C a :=
    e.commutes a
  have hGen (i : ℕ) :
      e ((atCentre K a μ).generator i) = horizontalRowGenerator K a μ i := by
    rw [generator, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hY,
      atCentre_polynomial, map_pow, map_sub, map_pow, map_sub, hX, hC]
    rfl
  have hMap : (atCentre K a μ).planeIdeal =
      (atCentre K a μ).ideal.map (planeEquiv K).symm.toRingHom :=
    (Ideal.map_symm (planeEquiv K).toRingEquiv).symm
  rw [namedIdeal, hMap, Ideal.map_map]
  change (atCentre K a μ).ideal.map e.toRingHom = _
  rw [ideal_eq_span, Ideal.map_span, ← Set.range_comp]
  congr 1
  exact congrArg Set.range (funext hGen)

/-- Horizontal translation of the named monomial family has exactly the
shifted row polynomials of the translated diagram. -/
theorem namedDiagramAffineFamily_coordinateChange_horizontalTranslation
    (a : K) (μ : YoungDiagram) :
    (namedDiagramAffineFamily K μ).coordinateChange (planeTranslation (a, 0)) =
      (atCentre K a μ).namedFamily (length_atCentre K a μ) := by
  apply AffineFamily.ext
  rw [AffineFamily.coordinateChange_ideal, namedDiagramAffineFamily_ideal,
    ← ideal_namedFamily_atCentre_zero K μ,
    show ((atCentre K 0 μ).namedFamily (length_atCentre K 0 μ)).ideal =
      (atCentre K 0 μ).namedIdeal from rfl]
  change ((atCentre K 0 μ).namedIdeal).map (planeTranslation (a, 0)).toRingHom =
    (atCentre K a μ).namedIdeal
  rw [namedIdeal_atCentre_eq_span K 0 μ, namedIdeal_atCentre_eq_span K a μ, Ideal.map_span,
    ← Set.range_comp]
  congr 1
  apply congrArg Set.range
  funext i
  simp [horizontalRowGenerator, planeTranslation_X, planeTranslationValue]

end QtSelection.Geometry.RowPolynomials
