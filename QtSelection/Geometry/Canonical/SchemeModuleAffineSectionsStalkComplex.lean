import QtSelection.Geometry.Canonical.SchemeModuleAffineSectionsStalk
import QtSelection.Geometry.Canonical.SchemeModuleAffineExtNaturality
import QtSelection.Geometry.Canonical.SchemeModuleNativeStalkExact
import QtSelection.Geometry.Canonical.SchemeModuleDualHomStalk

/-!
# Scalar extension of section complexes to native affine stalks
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CochainComplex HomologicalComplex QtSelection.Geometry.Cohomology
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

variable {R : CommRingCat.{u}} (x : PrimeSpectrum R)

local notation "X" => Spec R
set_option quotPrecheck false in
local notation "StalkRing" => (Spec R).presheaf.stalk x
local notation "G" => moduleSpecΓFunctor (R := R)
local notation "F" => schemeModuleStalkFunctor (Spec R) x
local notation "E" => ModuleCat.extendScalars (algebraMap R StalkRing)
local notation "c" => ComplexShape.up ℤ
local notation "G₁" => Functor.mapHomologicalComplex (G) c
local notation "F₁" => Functor.mapHomologicalComplex (F) c
local notation "E₁" => Functor.mapHomologicalComplex (E) c

private instance : (G).IsRightAdjoint := (tilde.adjunction (R := R)).isRightAdjoint

set_option backward.isDefEq.respectTransparency false in
/-- The section complex of a quasi-coherent cochain complex extends to its
literal stalk complex. -/
def schemeModuleAffineSectionsStalkComplexIso (K : CochainComplex (X).Modules ℤ)
    (hK : ∀ i : ℤ, (K.X i).IsQuasicoherent) :
    (E₁).obj ((G₁).obj K) ≅ (F₁).obj K := by
  refine HomologicalComplex.Hom.isoOfComponents (fun i ↦ ?_) ?_
  · let _ : (K.X i).IsQuasicoherent := hK i
    exact schemeModuleAffineSectionsStalkIso x (K.X i)
  · intro i j hij
    let _ : (K.X i).IsQuasicoherent := hK i
    let _ : (K.X j).IsQuasicoherent := hK j
    exact (schemeModuleAffineSectionsStalkIso_naturality x (K.d i j)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The section-to-stalk comparison is natural for a native map of complexes. -/
@[reassoc]
theorem schemeModuleAffineSectionsStalkComplexIso_naturality
    {K L : CochainComplex (X).Modules ℤ} (g : K ⟶ L)
    (hK : ∀ i : ℤ, (K.X i).IsQuasicoherent) (hL : ∀ i : ℤ, (L.X i).IsQuasicoherent) :
    (E₁).map ((G₁).map g) ≫ (schemeModuleAffineSectionsStalkComplexIso x L hL).hom =
      (schemeModuleAffineSectionsStalkComplexIso x K hK).hom ≫ (F₁).map g := by
  apply HomologicalComplex.hom_ext
  intro i
  let _ : (K.X i).IsQuasicoherent := hK i
  let _ : (L.X i).IsQuasicoherent := hL i
  exact schemeModuleAffineSectionsStalkIso_naturality x (g.f i)

end QtSelection.Geometry.Canonical
