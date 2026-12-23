import QtSelection.Geometry.Canonical.ModuleFrameMorphismExt
import QtSelection.Geometry.Canonical.ProjectiveGradedSectionEndomorphisms
import QtSelection.Geometry.Canonical.ProjectiveSectionCoefficientScalars
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistMorphism

/-!
# Base compatibility for the equivariant projective section model
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.GlueOfCocycle
open QtSelection.Algebra
open scoped DirectSum

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u v w

set_option quotPrecheck false
set_option maxHeartbeats 85000

private theorem directSum_of_twistTransition {Q : Type v} [Category.{w} Q] [Preadditive Q]
    (L : ℕ → Q) {Y : Q} {a b : ℕ} (h : a = b) (s : L b ⟶ Y) :
    DirectSum.of (fun d ↦ L d ⟶ Y) a (gradedMorphismTransition L h ≫ s) =
      DirectSum.of (fun d ↦ L d ⟶ Y) b s := by
  subst b
  rw [gradedMorphismTransition, eqToHom_refl, Category.id_comp]

section AbstractScalarAction

variable {S : Type u} [CommRing S] {σ : Type u} [SetLike σ S] [AddSubmonoidClass σ S]
  (grades : ℕ → σ) [GradedRing grades] {L : Type v} [Category.{w} L] [Preadditive L]
  (objects : ℕ → L) (target : L) (g : DirectSum.Gmodule (fun j ↦ grades j) (fun d ↦ objects d ⟶ target))
  (μ : ∀ d e, grades e → (objects (d + e) ⟶ objects d))
  (B : GradedMorphismPostcomposeData grades objects target g)

local notation "J" => (fun d ↦ objects d ⟶ target)

private theorem gradedPostcompose_eq_smul_of
    (p : grades 0) (φ : End target)
    (hμ : letI := g
      ∀ d (s : J d), GradedMonoid.GSMul.smul (A := fun j ↦ grades j) (M := J) p s =
        gradedMorphismPrecompose objects μ p s)
    (h : ∀ d (s : J d), μ d 0 p ≫ s = s ≫ φ.asHom)
    (d : ℕ) (s : J d) :
    letI := g
    letI := externalGradedModule grades J
    B.action φ (DirectSum.of J d s) = (p : S) • DirectSum.of J d s := by
  let := g
  let := externalGradedModule grades J
  rw [externalGradedModule_smul_of grades J p s, hμ, B.action_of, gradedMorphismPrecompose,
    directSum_of_twistTransition, h]
  rfl

private theorem gradedPostcompose_comp_eq_smul
    {A : Type u} [CommRing A] (ρ : A →+* End target) (a : A) (p : grades 0)
    (hμ : letI := g
      ∀ d (s : J d), GradedMonoid.GSMul.smul (A := fun j ↦ grades j) (M := J) p s =
        gradedMorphismPrecompose objects μ p s)
    (h : ∀ d (s : J d), μ d 0 p ≫ s = s ≫ (ρ a).asHom) :
    letI := g
    letI := externalGradedModule grades J
    ∀ (x : ⨁ d, J d), (B.action.comp ρ) a x = (p : S) • x := by
  let := g
  let := externalGradedModule grades J
  intro x
  rw [RingHom.comp_apply]
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | of d s => exact gradedPostcompose_eq_smul_of grades objects target g μ B p (ρ a) hμ h d s

end AbstractScalarAction

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {m : ℕ}
  {F : Scheme.Modules (projectiveSpace R (m + 1))}

local notation "N" => (m + 1)
local notation "I" => Fin (m + 1 + 1)
local notation "S" => MvPolynomial I R
local notation "U" => standardOpen R N
local notation "T" => negativeTwistingSheaf R N
local notation "C" => negativeTwistingCocycle R N
local notation "H" => projectiveGradedSectionPiece R N F
local notation "π₀" => projectiveSpaceToSpec R N

private theorem sectionMorphism_precompose_const_eq_postcompose (r : R) (φ : End F)
    (hφ : ∀ (i : I) (s : Γ(F, U i)),
      φ.asHom.val.app (op (U i)) s = ((π₀).constToPresheaf.app (op (U i))).hom r • s)
    {d : ℕ} (s : H d) :
    negativeTwistMultiplication R N d 0 (projectiveHomogeneousConstant R N r) ≫ s = s ≫ φ.asHom := by
  let U' := twistingCover R N
  let t (i : ULift.{u} I) := glueFrame (C d) i
  apply moduleMorphism_ext_of_frameCover U' (iSup_twistingCover R N) t (isFrameOn_glueFrame _)
  intro i
  let f := negativeTwistMultiplication R N d 0 (projectiveHomogeneousConstant R N r)
  have hf := (cocycleMorphismFrameCoefficient_smul (C (d + 0)) (C d) f i).symm
  rw [negativeTwistMultiplication_frameCoefficient, homogeneousRatioSection_constant] at hf
  let frame : Γ(T d, U i.down) := t i
  let scalar := ((π₀).constToPresheaf.app (op (U i.down))).hom r
  have hLocal : f.app (U i.down) frame = scalar • frame := hf
  exact (moduleMorphismEvaluate_precompose_smul frame frame f s scalar hLocal).trans
    (hφ i.down (s.app (U i.down) frame)).symm

local notation "𝒢" => projectiveGradedSectionGmodule (R := R) (n := N) (F := F)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "𝒞" => (projectiveSpace R (m + 1)).Modules
local notation "μ" => (fun d e p ↦ negativeTwistMultiplicationAddHom R N d e p)

variable {A : Type u} [CommRing A] [Algebra R A] (ρ : A →+* End F)

private abbrev projectiveScalarPostcomposeGeneric :=
  @gradedPostcompose_comp_eq_smul S _ (Submodule R S) _ _ 𝒜 MvPolynomial.gradedAlgebra
    𝒞 _ _ T F 𝒢 μ (projectiveGradedSectionActionData (R := R) (n := N) (F := F))

private abbrev sectionChartBaseAction (r : R) :=
  projectiveScalarPostcomposeGeneric (R := R) (m := m) (F := F) ρ (algebraMap R A r)
    (projectiveHomogeneousConstant R N r)

private abbrev sectionChartBaseActionScalarWitness (r : R) :=
  sectionChartBaseAction (R := R) (m := m) (F := F) ρ r
    (fun _ _ ↦ rfl)

/-- The finite algebra action on graded sections agrees with the literal
polynomial coefficient action as soon as its base scalars agree on the
actual affine chart sections. -/
abbrev projectiveGradedSectionEndHom_base_compat
    (hρ : ∀ (r : R) (i : Fin (m + 1 + 1)) (s : Γ(F, standardOpen R (m + 1) i)),
      (ρ (algebraMap R A r)).asHom.val.app (op (standardOpen R (m + 1) i)) s =
        ((projectiveSpaceToSpec R (m + 1)).constToPresheaf.app (op (standardOpen R (m + 1) i))).hom r • s)
    (r : R) (x : ⨁ d, (T d ⟶ F)) :=
  sectionChartBaseActionScalarWitness (R := R) (m := m) (F := F) ρ r
    (fun _ s ↦ sectionMorphism_precompose_const_eq_postcompose (R := R) (m := m) (F := F)
      r (ρ (algebraMap R A r)) (hρ r) s) x

end QtSelection.Geometry.Canonical.ProjectiveSpace
