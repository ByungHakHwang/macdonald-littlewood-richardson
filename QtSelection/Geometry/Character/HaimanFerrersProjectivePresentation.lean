import QtSelection.Geometry.Canonical.ProjectiveFiniteStructurePresentation
import QtSelection.Geometry.Character.HaimanFerrersProjective

/-!
# A finite projective presentation of Haiman's ordered direct image
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable
open Canonical.ProjectiveSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra


variable (K : Type u) [Field K] [Algebra ℚ K]
  {k : ℕ} (E : FerrersIndex.{u} ((k + 1) + 1))
  (T : Type u) [CommRing T] [IsNoetherianRing T] [Algebra K T]
  [Algebra (CoordinateRing K (ferrersWords E)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) T]

/-- The structure module on the actual ordered nested incidence, pushed
first to the ordinary incidence and then to its projective ambient,
has a finite homogeneous matrix presentation with arbitrary lower
bounds on the twist exponents. -/
theorem haimanFerrersProjectiveDirectImage_hasPolynomialTwistPresentation (D : ℕ) :
    HasPolynomialTwistPresentation T k
      ((Scheme.Modules.pushforward (haimanFerrersOrdinaryToProjective K E T)).obj
        ((Scheme.Modules.pushforward (haimanFerrersToOrdinary K E T)).obj
          (SheafOfModules.unit (haimanFerrersOrdered K E T).ringCatSheaf))) D :=
  hasPolynomialTwistPresentation_closedFiniteStructurePushforward T k
    (haimanFerrersToOrdinary K E T) (haimanFerrersOrdinaryToProjective K E T) D

end QtSelection.Geometry.Character
