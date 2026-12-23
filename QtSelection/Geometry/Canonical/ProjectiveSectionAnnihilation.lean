import QtSelection.Geometry.Canonical.ProjectiveSectionExtension
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistMorphism

/-!
# Annihilating a twist morphism which vanishes on a coordinate chart
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.GlueOfCocycle

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (m : ℕ)

local notation "N" => (m + 1)
local notation "I" => Fin (N + 1)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "P" => projectiveSpace R (m + 1)
local notation "U" => standardOpen R N
local notation "L" => negativeTwistingSheaf R N
local notation "C" => negativeTwistingCocycle R N

private theorem negativeTwistMorphism_ext_chartFrames
    {F : Scheme.Modules (projectiveSpace R (m + 1))}
    {d : ℕ} {φ ψ : L d ⟶ F}
    (h : ∀ j : I, φ.val.app (op (U j)) (glueFrame (C d) (ULift.up j)) =
      ψ.val.app (op (U j)) (glueFrame (C d) (ULift.up j))) :
    φ = ψ := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  ext s
  apply TopCat.Presheaf.IsSheaf.section_ext F.isSheaf
  intro x hx
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp ((iSup_twistingCover R N).symm ▸ Opens.mem_top x)
  let W := V.unop ⊓ U j.down
  let g := (homOfLE (inf_le_left : W ≤ V.unop)).op
  let h' := (homOfLE (inf_le_right : W ≤ U j.down)).op
  refine ⟨W, inf_le_left, ⟨hx, hj⟩, ?_⟩
  change F.val.map g (φ.val.app V s) = F.val.map g (ψ.val.app V s)
  rw [← PresheafOfModules.naturality_apply φ.val g, ← PresheafOfModules.naturality_apply ψ.val g]
  obtain ⟨a, ha⟩ := (isFrameOn_glueFrame (C d) j inf_le_right inf_le_right).2 ((L d).val.map g s)
  change a • ((L d).presheaf.map h' (glueFrame (C d) j) : Γ(L d, W)) =
    (L d).val.map g s at ha
  rw [← ha, (φ.val.app (op W)).hom.map_smul, (ψ.val.app (op W)).hom.map_smul]
  apply congrArg (fun z : Γ(F, W) ↦ a • z)
  change φ.val.app (op W) ((L d).val.map h' (glueFrame (C d) j)) =
    ψ.val.app (op W) ((L d).val.map h' (glueFrame (C d) j))
  rw [PresheafOfModules.naturality_apply φ.val h',
    PresheafOfModules.naturality_apply ψ.val h', h j.down]

private def projectiveCoordinatePower (i : I) (e : ℕ) : 𝒜 e :=
  ⟨MvPolynomial.X i ^ e, by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa only [one_mul] using (ProjSpace.X_mem_one R N i).pow e⟩

private theorem projectiveCoordinatePower_ratio (i j : I) (e : ℕ) :
    homogeneousRatioSection R N e (projectiveCoordinatePower R m i e) j =
      coordinateRatioSection R N j i ^ e := by
  unfold homogeneousRatioSection coordinateRatioSection
  rw [← map_pow]
  apply congrArg (Proj.awayToSection 𝒜 (MvPolynomial.X j)).hom
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_pow, HomogeneousLocalization.Away.val_mk, ProjSpace.ratio,
    HomogeneousLocalization.Away.val_mk, Localization.mk_pow]
  congr 1
  exact Subtype.ext (by simp)

private theorem chartVanishing_kill
    {F : Scheme.Modules (projectiveSpace R (m + 1))}
    [F.IsQuasicoherent] (i j : I) (t : Γ(F, U j))
    (ht : F.presheaf.map (homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op t = 0) :
    ∃ e : ℕ, coordinateRatioSection R N j i ^ e • t = 0 := by
  let f := coordinateRatioSection R N j i
  have q : IsAffineOpen (U j) :=
    Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one R N j) (by decide)
  have helper {W : (P).Opens} (hW : (P).basicOpen f = W) (h : W ≤ U j) :
      F.presheaf.map (homOfLE h).op t = 0 → ∃ e : ℕ, f ^ e • t = 0 := by
    subst W
    exact (basicOpenLocalization_of_isQuasicoherent F ⟨_, q⟩ f).2 t
  exact helper (basicOpen_coordinateRatioSection R N j i) inf_le_left ht

/-- If a map from a native negative twist vanishes on one standard
coordinate frame, a sufficiently high power of that coordinate
annihilates the global map. -/
theorem exists_coordinatePower_kills_negativeTwistMorphism
    {F : Scheme.Modules (projectiveSpace R (m + 1))}
    [F.IsQuasicoherent] {d : ℕ} (φ : L d ⟶ F) (i : I)
    (hi : φ.val.app (op (U i)) (glueFrame (C d) (ULift.up i)) = 0) :
    ∃ e : ℕ, negativeTwistMultiplication R N d e (projectiveCoordinatePower R m i e) ≫ φ = 0 := by
  let t (j : I) := φ.val.app (op (U j)) (glueFrame (C d) (ULift.up j))
  have ht (j : I) : F.presheaf.map (homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op (t j) = 0 := by
    let W := U j ⊓ U i
    let gj := (homOfLE (inf_le_left : W ≤ U j)).op
    let gi := (homOfLE (inf_le_right : W ≤ U i)).op
    change F.val.map gj (φ.val.app (op (U j)) (glueFrame (C d) (ULift.up j))) = 0
    rw [← PresheafOfModules.naturality_apply φ.val gj]
    change φ.val.app (op W) ((L d).presheaf.map gj (glueFrame (C d) (ULift.up j))) = 0
    rw [negativeTwistingFrame_transition (R := R) (n := N) d j i,
      (φ.val.app (op W)).hom.map_smul]
    change _ • φ.val.app (op W) ((L d).val.map gi (glueFrame (C d) (ULift.up i))) = 0
    rw [PresheafOfModules.naturality_apply φ.val gi, hi, map_zero, smul_zero]
  choose e he using fun j : I ↦ chartVanishing_kill R m i j (t j) (ht j)
  let B := ⨆ j : I, e j
  refine ⟨B, ?_⟩
  apply negativeTwistMorphism_ext_chartFrames R m
  intro j
  change φ.val.app (op (U j))
    ((negativeTwistMultiplication R N d B (projectiveCoordinatePower R m i B)).app (U j)
      (glueFrame (C (d + B)) (ULift.up j))) = 0
  let p := projectiveCoordinatePower R m i B
  have hc := cocycleMorphismFrameCoefficient_smul (C (d + B)) (C d)
    (negativeTwistMultiplication R N d B p) (ULift.up j)
  rw [negativeTwistMultiplication_frameCoefficient, projectiveCoordinatePower_ratio] at hc
  rw [← hc, (φ.val.app (op (U j))).hom.map_smul]
  change coordinateRatioSection R N j i ^ B • t j = _
  have hB : e j ≤ B := le_ciSup (Finite.bddAbove_range _) j
  rw [← Nat.sub_add_cancel hB, pow_add, mul_smul, he j, smul_zero]

end QtSelection.Geometry.Canonical.ProjectiveSpace
