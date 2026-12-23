import QtSelection.Geometry.Canonical.ModuleFrameMorphisms
import QtSelection.Geometry.Canonical.ProjectiveSectionDenominators
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Extending actual projective chart sections as twist morphisms
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.GlueOfCocycle

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {n : ℕ}

local notation "I" => Fin (n + 1)
local notation "P" => projectiveSpace R n
local notation "U" => standardOpen R n

private theorem iSup_standardOpens : ⨆ i : I, U i = ⊤ := by
  apply top_unique
  rw [← iSup_twistingCover R n]
  exact iSup_le fun i ↦ le_iSup (standardOpen R n) i.down

/-- The frame of a negative twist has reciprocal ratio to the corresponding
frame at another homogeneous coordinate. -/
theorem negativeTwistingFrame_transition (d : ℕ) (j k : I) :
    let L := negativeTwistingSheaf R n d
    let sj := glueFrame (negativeTwistingCocycle R n d) (ULift.up j)
    let sk := glueFrame (negativeTwistingCocycle R n d) (ULift.up k)
    L.presheaf.map (homOfLE (inf_le_left : U j ⊓ U k ≤ U j)).op sj =
      rO (inf_le_left : U j ⊓ U k ≤ U j) (coordinateRatioSection R n j k) ^ d •
        L.presheaf.map (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)).op sk := by
  dsimp only
  let L := negativeTwistingSheaf R n d
  let h : U j ⊓ U k ≤ U k ⊓ U j := le_of_eq (inf_comm _ _)
  have e := congrArg (fun z : Γ(L, U k ⊓ U j) ↦ L.presheaf.map (homOfLE h).op z)
    (map_glueFrame_eq_smul (negativeTwistingCocycle R n d) (ULift.up k) (ULift.up j))
  change L.presheaf.map (homOfLE h).op
      (L.presheaf.map (homOfLE (inf_le_right : U k ⊓ U j ≤ U j)).op
        (glueFrame (negativeTwistingCocycle R n d) (ULift.up j))) =
    L.presheaf.map (homOfLE h).op
      ((negativeTwistingCocycle R n d).u (ULift.up k) (ULift.up j) •
        L.presheaf.map (homOfLE (inf_le_left : U k ⊓ U j ≤ U k)).op
          (glueFrame (negativeTwistingCocycle R n d) (ULift.up k))) at e
  rw [L.map_smul, ← L.presheaf.map_comp_apply, ← L.presheaf.map_comp_apply] at e
  change _ = rO h ((negativeTwistingCocycle R n d).u (ULift.up k) (ULift.up j)) • _ at e
  change _ = rO h
    ((rO (le_of_eq (inf_comm _ _)) (rO inf_le_left (coordinateRatioSection R n j k))) ^ d) • _ at e
  rw [map_pow, rO_rO, rO_rO] at e
  exact e

/-- On a quasi-coherent module on projective space, each section of a
coordinate chart is the image of its standard frame under a global
map from a negative twist of arbitrarily large degree. -/
theorem exists_negativeTwistMorphism_of_chartSection
    (F : Scheme.Modules (projectiveSpace R n))
    [F.IsQuasicoherent] (i : I) (s : Γ(F, U i)) (D : ℕ) :
    ∃ d ≥ D, ∃ φ : negativeTwistingSheaf R n d ⟶ F,
      φ.val.app (op (U i)) (glueFrame (negativeTwistingCocycle R n d) (ULift.up i)) = s := by
  obtain ⟨d, hd, t, hti, ht⟩ := exists_projectiveTwistChartSections F i s D
  let f (j : I) := glueFrame (negativeTwistingCocycle R n d) (ULift.up j)
  let hf (j : I) : IsFrameOn (f j) (U j) :=
    isFrameOn_glueFrame (negativeTwistingCocycle R n d) (ULift.up j)
  let a (j k : I) : Γ(P, U j ⊓ U k) :=
    rO (inf_le_left : U j ⊓ U k ≤ U j) (coordinateRatioSection R n j k) ^ d
  let ha (j k : I) := negativeTwistingFrame_transition (R := R) (n := n) d j k
  refine ⟨d, hd, moduleMorphismOfFrameImages U iSup_standardOpens f hf t a ha ht, ?_⟩
  exact (moduleMorphismOfFrameImages_apply U iSup_standardOpens f hf t a ha ht i).trans hti

end QtSelection.Geometry.Canonical.ProjectiveSpace
