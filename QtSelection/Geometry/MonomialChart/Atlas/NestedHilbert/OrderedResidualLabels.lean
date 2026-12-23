import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedResidualProjection
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedSplit

/-!
# The label of a residual plane point

A single ordered label is the affine plane. The second block of size one
in the ordered splitting is the last-label morphism.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)
open MvPolynomial

universe u

variable (S : Type u) [CommRing S]

local notation "Plane" => Spec (CommRingCat.of (MvPolynomial PlaneVar S))
local notation "planeBase" => Spec.algebraMap S (MvPolynomial PlaneVar S)

private def planeSingleLabelVariables : PlaneVar ≃ (OrderedLabel.{u} 1 × Bool) where
  toFun v := (⟨Fin.last 0⟩, match v with | .x => false | .y => true)
  invFun p := if p.2 then .y else .x
  left_inv := by intro v; cases v <;> rfl
  right_inv := by
    rintro ⟨i, b⟩
    cases b <;> exact Prod.ext (Subsingleton.elim _ _) rfl

/-- A singleton ordered point is canonically a point of the affine plane. -/
def orderedSingletonPlaneIso : orderedPointSpace S 1 ≅ Plane :=
  let e := MvPolynomial.renameEquiv S (planeSingleLabelVariables.{u})
  Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op

@[simp]
theorem orderedSingletonPlaneIso_hom : (orderedSingletonPlaneIso S).hom = orderedLastPointMap S 0 := rfl

@[reassoc (attr := simp)]
theorem orderedSingletonPlaneIso_inv_overBase :
    (orderedSingletonPlaneIso S).inv ≫ orderedPointToBase S 1 = planeBase := by
  rw [← orderedLastPointMap_overBase S 0, ← orderedSingletonPlaneIso_hom, Iso.inv_hom_id_assoc]

/-- The second block with one label is the last plane point. -/
@[reassoc]
theorem orderedSecondBlockMap_comp_orderedSingletonPlaneIso (n : ℕ) :
    orderedSecondBlockMap S n 1 ≫ (orderedSingletonPlaneIso S).hom = orderedLastPointMap S n := by
  rw [orderedSingletonPlaneIso_hom]
  change Spec.map (CommRingCat.ofHom (rename (R := S)
      (fun p : OrderedLabel.{u} 1 × Bool ↦ ((⟨Fin.natAdd n p.1.down⟩, p.2) :
        OrderedLabel.{u} (n + 1) × Bool))).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (rename (R := S)
      (fun v : PlaneVar ↦ ((⟨Fin.last 0⟩, match v with | .x => false | .y => true) :
        OrderedLabel.{u} 1 × Bool))).toRingHom) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, orderedLastPointMap]
  apply congrArg (fun f : MvPolynomial PlaneVar S →+* OrderedCoordinateRing S (n + 1) ↦
    Spec.map (CommRingCat.ofHom f))
  apply MvPolynomial.ringHom_ext
  · intro s
    simp
  · intro v
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
    cases v <;> rfl

variable {L : Type u} [CommRing L] [Algebra S L]

/-- On an affine point, the last-label map evaluates the last ordered pair. -/
@[reassoc]
theorem orderedPointOf_comp_orderedLastPointMap (n : ℕ) (p : OrderedLabel.{u} (n + 1) → L × L) :
    orderedPointOf S p ≫ orderedLastPointMap S n =
      Spec.map (CommRingCat.ofHom (aeval (R := S) (fun v : PlaneVar ↦ match v with
        | .x => (p ⟨Fin.last n⟩).1
        | .y => (p ⟨Fin.last n⟩).2)).toRingHom) := by
  rw [orderedLastPointMap, orderedPointOf, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f : MvPolynomial PlaneVar S →+* L ↦ Spec.map (CommRingCat.ofHom f))
  apply MvPolynomial.ringHom_ext
  · intro s
    simp [orderedPointEval]
  · intro v
    cases v <;> simp [orderedPointEval]

/-- The actual plane point becomes the constant singleton tuple. -/
theorem specMap_aeval_comp_orderedSingletonPlaneIso_inv (c : PlaneVar → L) :
    Spec.map (CommRingCat.ofHom (aeval (R := S) c).toRingHom) ≫ (orderedSingletonPlaneIso S).inv =
      orderedPointOf S (fun _ : OrderedLabel.{u} 1 ↦ (c .x, c .y)) := by
  apply (cancel_mono (orderedSingletonPlaneIso S).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, orderedSingletonPlaneIso_hom,
    orderedPointOf_comp_orderedLastPointMap]
  congr 4
  funext v
  cases v <;> rfl

end QtSelection.Geometry.MonomialChart.Atlas
