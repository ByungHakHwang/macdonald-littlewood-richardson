import QtSelection.Geometry.AffineBaseStalk
import QtSelection.Geometry.Canonical.SmoothClosedImmersionRegular

/-!
# The cotangent sequence at a smooth closed immersion stalk
-/

noncomputable section

open AlgebraicGeometry CategoryTheory KaehlerDifferential RingTheory.Sequence
open scoped TensorProduct

namespace QtSelection.Geometry

universe u

private theorem structureGerm_comp_spec_stalkIso {K : Type u} [CommRing K]
    (p : PrimeSpectrum K) :
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (Spec (CommRingCat.of K)).presheaf.germ ⊤ p trivial) ≫
      (Spec.stalkIso (CommRingCat.of K) p).hom =
        CommRingCat.ofHom (algebraMap K (Localization.AtPrime p.asIdeal)) := by
  simp

/-- The structural algebra of a stalk at a smooth point is formally smooth
over the affine base. -/
theorem structureStalkMap_formallySmooth_of_mem_smoothLocus {K : Type u} [CommRing K]
    {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFinitePresentation π] (x : X)
    (hx : x ∈ π.smoothLocus) : (structureStalkMap π x).hom.FormallySmooth := by
  let p : PrimeSpectrum K := π x
  let α := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
    (Spec (CommRingCat.of K)).presheaf.germ ⊤ p trivial
  let e := Spec.stalkIso (CommRingCat.of K) p
  have hα : α.hom.FormallySmooth := by
    apply (RingHom.FormallySmooth.respectsIso.cancel_right_isIso α e.hom).mp
    rw [← CommRingCat.hom_comp, show α ≫ e.hom = _ from structureGerm_comp_spec_stalkIso p]
    exact RingHom.formallySmooth_algebraMap.mpr (.of_isLocalization p.asIdeal.primeCompl)
  have hπ : (π.stalkMap x).hom.FormallySmooth := Scheme.Hom.mem_smoothLocus.mp hx
  change (α ≫ π.stalkMap x).hom.FormallySmooth
  rw [CommRingCat.hom_comp]
  exact hα.comp hπ

/-- A finite-type morphism to an affine base induces an essentially
finite-type algebra on every literal stalk. -/
theorem structureStalkMap_essFiniteType {K : Type u} [CommRing K]
    {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType π] (x : X) :
    (structureStalkMap π x).hom.EssFiniteType := by
  let p : PrimeSpectrum K := π x
  let α := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
    (Spec (CommRingCat.of K)).presheaf.germ ⊤ p trivial
  let e := Spec.stalkIso (CommRingCat.of K) p
  have hα : α.hom.EssFiniteType := by
    apply (RingHom.EssFiniteType.respectsIso.cancel_right_isIso α e.hom).mp
    rw [← CommRingCat.hom_comp, show α ≫ e.hom = _ from structureGerm_comp_spec_stalkIso p]
    exact RingHom.essFiniteType_algebraMap.mpr (.of_isLocalization _ p.asIdeal.primeCompl)
  change (α ≫ π.stalkMap x).hom.EssFiniteType
  rw [CommRingCat.hom_comp]
  exact hα.comp (LocallyOfFiniteType.stalkMap π x)

/-- The structural stalk maps of a morphism over an affine base give the
expected scalar tower. -/
theorem isScalarTower_structureStalkMap {K : Type u} [CommRing K]
    {X Y : Scheme.{u}} (j : X ⟶ Y) (π : Y ⟶ Spec (CommRingCat.of K)) (x : X) :
    let S := Y.presheaf.stalk (j x)
    let U := X.presheaf.stalk x
    let _ : Algebra K S := (structureStalkMap π (j x)).hom.toAlgebra
    let _ : Algebra K U := (structureStalkMap (j ≫ π) x).hom.toAlgebra
    let _ : Algebra S U := (j.stalkMap x).hom.toAlgebra
    IsScalarTower K S U := by
  let _ : Algebra K (Y.presheaf.stalk (j x)) := (structureStalkMap π (j x)).hom.toAlgebra
  let _ : Algebra K (X.presheaf.stalk x) := (structureStalkMap (j ≫ π) x).hom.toAlgebra
  let _ : Algebra (Y.presheaf.stalk (j x)) (X.presheaf.stalk x) := (j.stalkMap x).hom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (structureStalkMap_comp j π x)).symm

end QtSelection.Geometry
