import QtSelection.Geometry.Canonical.AffineCanonicalFrameAtPrime
import QtSelection.Geometry.Canonical.ProjectiveAbsoluteCanonicalForms
import QtSelection.Geometry.Canonical.ProjectiveCanonicalLine
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.SchemeModuleTensorUnit

/-!
# Absolute and relative canonical lines in an affine base frame

A coefficient cotangent basis normalizes the absolute volume forms.
They glue with the relative negative-twist transition, yielding the
actual determinant comparison in that base frame.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory Opposite
open Scheme.Modules Scheme.Modules.GlueOfCocycle Module MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable (K R : Type u) [CommRing K] [CommRing R] [Algebra K R]
  (n : ℕ) {d : ℕ}
  (b : Basis (Fin d) R (CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap K R))))

local notation "𝒜" => homogeneousSubmodule (Fin (n + 1 + 1)) R
local notation "f" => projectiveSpaceToSpec R (n + 1)
local notation "g" => projectiveSpaceToSpec R (n + 1) ≫ Spec.algebraMap K R
local notation "L" => relativeExteriorCotangentSheaf K (g) (d + (n + 1))
local notation "W" => twistingCover R (n + 1)
local notation "c" => negativeTwistingCocycle R (n + 1) (n + 2)

/-- The absolute volume is a frame on its standard chart. -/
theorem projectiveAbsoluteExteriorVolume_isFrame (i : ULift.{u} (Fin (n + 1 + 1))) :
    IsFrameOn (M := L) (U := W i) (projectiveAbsoluteExteriorVolume K R n b i.down le_rfl) (W i) := by
  have hW : IsAffineOpen (W i) :=
    Proj.isAffineOpen_basicOpen 𝒜 (X i.down) (X_mem_one R (n + 1) i.down) one_pos
  exact isFrameOn_relativeExteriorCotangentSheafify_of_isAffineOpen K (g) (d + (n + 1))
    hW (projectiveAbsoluteExteriorForm K R n b i.down le_rfl)
      (projectiveAbsoluteExteriorForm_bijective_smul K R n b i.down)

/-- A displayed coefficient cotangent basis identifies the absolute
canonical line with the native relative negative twist. -/
def projectiveAbsoluteCanonicalLineIso : negativeTwistingSheaf R (n + 1) (n + 2) ≅ L :=
  frameCocycleGlueIso c (fun i => projectiveAbsoluteExteriorVolume K R n b i.down le_rfl)
    (projectiveAbsoluteExteriorVolume_isFrame K R n b)
    (projectiveAbsoluteExteriorVolume_transition K R n b) (iSup_twistingCover R (n + 1))

@[simp]
theorem projectiveAbsoluteCanonicalLineIso_hom_glueFrame (i : ULift.{u} (Fin (n + 1 + 1))) :
    (projectiveAbsoluteCanonicalLineIso K R n b).hom.app (W i) (glueFrame c i) =
      projectiveAbsoluteExteriorVolume K R n b i.down le_rfl :=
  frameCocycleGlueIso_hom_app_glueFrame c (fun i => projectiveAbsoluteExteriorVolume K R n b i.down le_rfl)
    (projectiveAbsoluteExteriorVolume_isFrame K R n b)
    (projectiveAbsoluteExteriorVolume_transition K R n b) (iSup_twistingCover R (n + 1)) i

/-- In a coefficient cotangent frame, the absolute canonical line is the
relative canonical line tensor the pullback of the coefficient canonical line. -/
def projectiveCanonicalDeterminantTransitivityIso :
    L ≅ schemeModuleTensor (relativeExteriorCotangentSheaf R f (n + 1))
      ((Scheme.Modules.pullback f).obj (relativeExteriorCotangentSheaf K (Spec.algebraMap K R) d)) :=
  (projectiveAbsoluteCanonicalLineIso K R n b).symm ≪≫ projectiveCanonicalLineIso R n ≪≫
    (schemeModuleTensorUnitIso (relativeExteriorCotangentSheaf R f (n + 1))).symm ≪≫
    (schemeModuleTensorCongrRight (relativeExteriorCotangentSheaf R f (n + 1))
      ((Scheme.Modules.pullback f).mapIso (affineBaseCanonicalLineIsoUnit K R b) ≪≫
        schemeModulePullbackUnitIso f)).symm

/-- Over a local coefficient algebra with finite formally smooth
differentials, the base frame can be chosen from its cotangent module. -/
def projectiveCanonicalDeterminantTransitivityIsoOfLocal
    [IsLocalRing R] [Algebra.FormallySmooth K R] [Module.Finite R (KaehlerDifferential K R)] :
    let d := Module.finrank R (KaehlerDifferential K R)
    relativeExteriorCotangentSheaf K (g) (d + (n + 1)) ≅
      schemeModuleTensor (relativeExteriorCotangentSheaf R f (n + 1))
        ((Scheme.Modules.pullback f).obj (relativeExteriorCotangentSheaf K (Spec.algebraMap K R) d)) :=
  projectiveCanonicalDeterminantTransitivityIso K R n (affineBaseCotangentFinBasisOfLocal K R)

/-- The determinant transitivity isomorphism on the actual projective
space over any prime localization of a smooth affine coefficient algebra. -/
def projectiveCanonicalDeterminantTransitivityIsoAtPrime
    (A : Type u) [CommRing A] [Algebra K A] [Algebra.Smooth K A]
    (p : Ideal A) [p.IsPrime] :
    let T := Localization.AtPrime p
    let d := Module.finrank T (KaehlerDifferential K T)
    let πT := projectiveSpaceToSpec T (n + 1)
    relativeExteriorCotangentSheaf K (πT ≫ Spec.algebraMap K T) (d + (n + 1)) ≅
      schemeModuleTensor (relativeExteriorCotangentSheaf T πT (n + 1))
        ((Scheme.Modules.pullback πT).obj (relativeExteriorCotangentSheaf K (Spec.algebraMap K T) d)) :=
  projectiveCanonicalDeterminantTransitivityIso K (Localization.AtPrime p) n
    (affineBaseCotangentFinBasisAtPrime K A p)

end QtSelection.Geometry.Canonical.ProjectiveSpace
