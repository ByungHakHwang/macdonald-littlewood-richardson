import QtSelection.Geometry.Character.HaimanFerrersProjectivePresentation
import QtSelection.Geometry.Canonical.ProjectivePresentationResolutionTarget

/-!
# The bounded native twist resolution of the Haiman direct image
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable
open Canonical.ProjectiveSpace QtSelection.Algebra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false
set_option maxHeartbeats 2200000

set_option hygiene false
local notation "Y" => haimanFerrersOrdered K E T
local notation "p" => haimanFerrersToOrdinary K E T
local notation "i" => haimanFerrersOrdinaryToProjective K E T
local notation "F" => (Scheme.Modules.pushforward i).obj
  ((Scheme.Modules.pushforward p).obj (SheafOfModules.unit (Y).ringCatSheaf))
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K]
  {k : ℕ} (E : FerrersIndex.{u} ((k + 1) + 1))
  (T : Type u) [CommRing T] [IsRegularLocalRing T] [Algebra K T]
  [Algebra (CoordinateRing K (ferrersWords E)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) T]

omit [IsRegularLocalRing T] in
/-- The two finite direct images preserve quasi-coherence of the actual
ordered structure module. -/
theorem haimanFerrersProjectiveDirectImage_isQuasicoherent : (F).IsQuasicoherent := by
  have := Cohomology.structureUnit_isQuasicoherent (Y)
  have := Canonical.isQuasicoherent_affinePushforward (p) (SheafOfModules.unit (Y).ringCatSheaf)
  exact Canonical.isQuasicoherent_affinePushforward (i)
    ((Scheme.Modules.pushforward (p)).obj (SheafOfModules.unit (Y).ringCatSheaf))

/-- Over a regular local Ferrers coefficient ring, the actual iterated
structure direct image has a bounded resolution by the negative twists
of the given projective ambient. The augmentation agrees with the
localized graded resolution on every standard affine chart. -/
theorem exists_haimanFerrersProjectiveTwistResolution (D : ℕ) :
    ∃ (M : FiniteGradedModule (polynomialHomogeneousGrade T (Fin ((k + 1) + 1))) D) (d : ℕ)
      (C : FiniteGradedFreeResolution M d) (g : polynomialResolutionTwistTerm C 0 ⟶ F),
      Nonempty (PolynomialResolutionSheafTarget C g) := by
  have := haimanFerrersProjectiveDirectImage_isQuasicoherent K E T
  exact exists_projectivePolynomialTwistResolution (F)
    (haimanFerrersProjectiveDirectImage_hasPolynomialTwistPresentation K E T D)

end QtSelection.Geometry.Character
