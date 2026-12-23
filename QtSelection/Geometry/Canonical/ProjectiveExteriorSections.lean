import QtSelection.Geometry.Canonical.ProjectiveOrientedWedge
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.RelativeExteriorAffine
import QtSelection.Geometry.Canonical.RelativeVolumeForm

/-!
# Genuine projective volume sections and their transition

Apply the sectionwise exterior identity to the universal relative
differential, then pass to the sheaf of relative exterior differentials.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory Opposite
open Scheme.Modules Scheme.Modules.GlueOfCocycle

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "P" => projectiveSpace R (n + 1)
local notation "U" => standardOpen R (n + 1)
local notation "f" => projectiveSpaceToSpec R (n + 1)
local notation "Ω" => relativeCotangentPresheaf R f
local notation "E" => relativeExteriorCotangentPresheaf R f (n + 1)
local notation "L" => relativeExteriorCotangentSheaf R f (n + 1)

set_option backward.isDefEq.respectTransparency false

private def relativeRatioDifferentials (i : Fin (n + 1 + 1)) {V : (P).Opens} (h : V ≤ U i)
    (k : Fin (n + 1)) : (Ω).obj (op V) :=
  relativeSectionDerivation R f V (rO h (coordinateRatioSection R (n + 1) i (projectiveChartFrame i k).val))

/-- The oriented wedge in the presheaf of relative exterior differentials. -/
def projectiveExteriorForm (i : Fin (n + 1 + 1)) {V : (P).Opens} (h : V ≤ U i) :
    (E).obj (op V) :=
  relativeVolumeForm R f (Equiv.Perm.sign (Equiv.swap 0 i)) (relativeRatioDifferentials R n i h)

/-- The actual exterior form is compatible with every restriction
inside a standard chart. -/
theorem projectiveExteriorForm_restrict (i : Fin (n + 1 + 1))
    {V W : (P).Opens} (h : V ≤ U i) (k : W ≤ V) :
    (E).map (homOfLE k).op (projectiveExteriorForm R n i h) =
      projectiveExteriorForm R n i (k.trans h) :=
  relativeVolumeForm_restrict R f _ k _ _ fun _ ↦
    (relativeSectionDerivation_restrict R f k _).trans
      (congrArg (relativeSectionDerivation R f W) (rO_rO h k _))

private theorem projectiveExteriorForm_transition (i j : ULift.{u} (Fin (n + 1 + 1)))
    {V : (P).Opens} (h : V ≤ U i.down ⊓ U j.down) :
    projectiveExteriorForm R n j.down (h.trans inf_le_right) =
      rO h ((negativeTwistingCocycle R (n + 1) (n + 2)).u i j) •
        projectiveExteriorForm R n i.down (h.trans inf_le_left) :=
  projectiveOrientedRatioWedge_transition R i j h (relativeSectionDerivation R f V)

/-- The sheafification of the oriented volume form on a standard chart or
one of its subopens. -/
def projectiveExteriorVolume (i : Fin (n + 1 + 1)) {V : (P).Opens} (h : V ≤ U i) : Γ(L, V) :=
  relativeVolume R f (projectiveExteriorForm R n i h)

theorem projectiveExteriorVolume_restrict (i : Fin (n + 1 + 1))
    {V W : (P).Opens} (h : V ≤ U i) (k : W ≤ V) :
    (L).presheaf.map (homOfLE k).op (projectiveExteriorVolume R n i h) =
      projectiveExteriorVolume R n i (k.trans h) :=
  (relativeVolume_restrict R f k _).trans
    (congrArg (relativeVolume R f) (projectiveExteriorForm_restrict R n i h k))

/-- The sheafified chart volumes satisfy the actual negative-twist cocycle. -/
theorem projectiveExteriorVolume_transition
    (i j : ULift.{u} (Fin (n + 1 + 1))) :
    (L).presheaf.map (homOfLE inf_le_right).op (projectiveExteriorVolume R n j.down le_rfl) =
      ((negativeTwistingCocycle R (n + 1) (n + 2)).u i j) •
        (L).presheaf.map (homOfLE inf_le_left).op (projectiveExteriorVolume R n i.down le_rfl) := by
  have h := projectiveExteriorForm_transition R n i j le_rfl
  rw [rO_refl] at h
  rw [projectiveExteriorVolume_restrict, projectiveExteriorVolume_restrict]
  exact (congrArg (relativeVolume R f) h).trans (relativeVolume_smul R f _ _)

end QtSelection.Geometry.Canonical.ProjectiveSpace
