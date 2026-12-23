import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.LengthOne
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.Lift

/-!
# The ordered projection in length one
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable
open QuadraticChart (PlaneVar)

universe u

private def planeVarEquivOneLabel : PlaneVar ≃ OrderedLabel.{u} 1 × Bool where
  toFun
    | .x => (default, false)
    | .y => (default, true)
  invFun i := if i.2 then .y else .x
  left_inv i := by cases i <;> rfl
  right_inv := by
    rintro ⟨i, b⟩
    rw [Subsingleton.elim i (default : OrderedLabel.{u} 1)]
    cases b <;> rfl

variable (S : Type u) [CommRing S]

private abbrev oneChartRingEquiv (D : FerrersIndex.{u} 1) :
    CoordinateRing S (ferrersWords D) ≃ₐ[S] OrderedCoordinateRing S 1 :=
  (ferrersChartRingLengthOneEquiv S D).trans (renameEquiv S planeVarEquivOneLabel)

private theorem oneChartRingEquiv_cycleForm (D : FerrersIndex.{u} 1) :
    (pointOfHom (oneChartRingEquiv S D).toAlgHom).cycleForm =
      orderedPointForm (universalOrderedPoint (n := 1) S) := by
  change (pointOfHom ((renameEquiv S planeVarEquivOneLabel).toAlgHom.comp (homOfPoint _))).cycleForm = _
  rw [pointOfHom_comp, pointOfHom_homOfPoint, MatrixPoint.cycleForm, orderedPointForm_eq_diagonal]
  simp only [CycleForm.form, Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply,
    CycleForm.pencil, Matrix.of_apply, Matrix.diagonal_apply_eq]
  change _ - Polynomial.C (X false * C (rename planeVarEquivOneLabel (X PlaneVar.x)) +
    X true * C (rename planeVarEquivOneLabel (X PlaneVar.y))) = _
  rw [rename_X, rename_X]
  rfl

private theorem orderedPointOf_universal_one :
    orderedPointOf S (universalOrderedPoint (n := 1) S) = 𝟙 (orderedPointSpace S 1) := by
  have hEval : orderedPointEval S (universalOrderedPoint (n := 1) S) = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, b⟩
    cases b <;> simp [orderedPointEval, universalOrderedPoint]
  change Spec.map (CommRingCat.ofHom (orderedPointEval S (universalOrderedPoint (n := 1) S)).toRingHom) = _
  rw [hEval]
  exact Spec.map_id (CommRingCat.of (OrderedCoordinateRing S 1))

variable [Algebra ℚ S] [_root_.IsReduced S]

/-- The length-one ordered projection is the identification with the plane of labels. -/
instance isospectralToOrderedPoints_lengthOne_isIso :
    IsIso (isospectralToOrderedPoints S Nat.one_pos) := by
  let D := lengthOneFerrersIndex.{u}
  let e := (oneChartRingEquiv S D).toRingEquiv.toCommRingCatIso
  let eH : orderedPointSpace S 1 ≅ ferrersScheme S Nat.one_pos :=
    Scheme.Spec.mapIso e.op ≪≫ asIso (ferrersChartInclusion S Nat.one_pos D)
  let f := eH.hom
  let p := universalOrderedPoint (n := 1) S
  let g := orderedPointOf S p
  let r := (oneChartRingEquiv S D).toAlgHom
  have hr : e.hom = CommRingCat.ofHom r.toRingHom := by
    exact CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  have hf : f = Spec.map (CommRingCat.ofHom r.toRingHom) ≫ ferrersChartInclusion S Nat.one_pos D := by
    change Spec.map e.hom ≫ _ = _
    rw [hr, asIso_hom]
  have h : f ≫ ferrersCycleMap S Nat.one_pos = g ≫ orderedCycleMap S 1 := by
    rw [hf]
    exact (chartOrderedPoint_compatible_iff S Nat.one_pos D r p).mpr (oneChartRingEquiv_cycleForm S D)
  let a := isospectralLift S Nat.one_pos f g h
  have ha : a ≫ isospectralToHilbert S Nat.one_pos = f := isospectralLift_toHilbert S _ _ _ _
  let : IsIso (a ≫ isospectralToHilbert S Nat.one_pos) := ha.symm ▸ eH.isIso_hom
  let : IsIso a := IsIso.of_isIso_comp_right a (isospectralToHilbert S Nat.one_pos)
  exact isIso_of_hom_comp_eq_id a ((isospectralLift_toOrderedPoints S Nat.one_pos f g h).trans
    (orderedPointOf_universal_one S))

end QtSelection.Geometry.MonomialChart.Atlas
