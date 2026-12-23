import QtSelection.Algebra.FiniteHomogeneousEquivariantSpan
import QtSelection.Algebra.HomogeneousPolynomialGrading
import QtSelection.Geometry.Canonical.ProjectiveFiniteSectionGenerators
import QtSelection.Geometry.Canonical.ProjectiveGradedSectionEndomorphisms
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Finite equivariant graded models for projective sections
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory
open QtSelection.Algebra
open scoped DirectSum

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u v

set_option maxHeartbeats 75000

/-- A finite graded section model with an injective inclusion and maps
induced by the coefficient algebra. -/
private structure FiniteEquivariantSectionModel {S A V : Type u} [CommRing S]
    [AddCommMonoid V] [Module S V] (ringGrade : ℕ → AddSubmonoid S) (lower : ℕ) where
  gradedModule : FiniteGradedModule ringGrade lower
  inclusion : gradedModule.obj →ₗ[S] V
  inclusion_injective : Function.Injective inclusion
  coefficientHom : A → FiniteGradedModule.Hom gradedModule gradedModule

section Abstract

set_option quotPrecheck false
set_option hygiene false
local notation "H₀" => (fun d ↦ T d ⟶ F)
local notation "D₀" => (⨁ d, H₀ d)
set_option hygiene true

variable (R : Type u) {S A : Type u} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] [Module.Finite R A]
  {σ : Type u} [SetLike σ S] [AddSubmonoidClass σ S]
  (α : ℕ → σ) [GradedRing α]
  {C : Type v} [Category.{u} C] [Preadditive C] (T : ℕ → C) (F : C)
  (G : DirectSum.Gmodule (fun d ↦ α d) (fun d ↦ T d ⟶ F))
  (B : GradedMorphismPostcomposeData α T F G) (ρ : A →+* End F)

private def postcompositionBaseCompatible : Prop :=
  letI := G
  letI := externalGradedModule α H₀
  ∀ (r : R) (x : D₀), (B.action.comp ρ) (algebraMap R A r) x = algebraMap R S r • x

private def finitePostcompositionGradedModel
    (ringGrade : ℕ → AddSubmonoid S) [GradedRing ringGrade]
    (hGrade : ∀ d x, x ∈ α d ↔ x ∈ ringGrade d)
    {ι : Type u} [Finite ι] (degree : ι → ℕ) (s : ∀ i, H₀ (degree i))
    (lower : ℕ) (hlower : ∀ i, lower ≤ degree i)
    (hρ : postcompositionBaseCompatible R α T F G B ρ) :
    letI := G
    letI := externalGradedModule α H₀
    {M : FiniteEquivariantSectionModel (A := A) (V := D₀) ringGrade lower //
      (∀ d x, x ∈ M.gradedModule.grade d → M.inclusion x ∈ externalGradedModuleGrade H₀ d) ∧
      (∀ i, ∃ x ∈ M.gradedModule.grade (degree i), M.inclusion x = DirectSum.of H₀ (degree i) (s i)) ∧
      (∀ (a : A) (x : M.gradedModule.obj),
        M.inclusion ((M.coefficientHom a).toLinearMap x) = B.action (ρ a) (M.inclusion x))} := by
  letI := G
  letI := externalGradedModule α H₀
  letI : SetLike.GradedSMul ringGrade (externalGradedModuleGrade H₀) := by
    constructor
    intro i j a x ha hx
    exact (externalGradedModuleGrade_smul α H₀).smul_mem ((hGrade i a).mpr ha) hx
  let action := B.action.comp ρ
  let v (i : ι) : D₀ := DirectSum.of H₀ (degree i) (s i)
  have hAct (a : A) (d : ℕ) (x : D₀) (hx : x ∈ externalGradedModuleGrade H₀ d) :
      action a x ∈ externalGradedModuleGrade H₀ d := by
    obtain ⟨t, rfl⟩ := hx
    exact ⟨t ≫ (ρ a).asHom, (B.action_of (ρ a) d t).symm⟩
  have hv (i : ι) : v i ∈ externalGradedModuleGrade H₀ (degree i) := ⟨s i, rfl⟩
  let M := finiteHomogeneousEquivariantSpan ringGrade (externalGradedModuleGrade H₀) action
    v degree hρ hAct hv lower hlower
  let W := finiteEquivariantSpan action v
  refine ⟨{
    gradedModule := M
    inclusion := W.subtype
    inclusion_injective := Subtype.val_injective
    coefficientHom := fun a ↦ {
      toLinearMap := finiteEquivariantSpanAction action v a
      map_mem_grade := fun d x hx ↦ hAct a d x.val hx } }, ?_⟩
  exact ⟨fun _ _ hx ↦ hx, fun i ↦ ⟨⟨v i, mem_finiteEquivariantSpan action v i⟩, hv i, rfl⟩,
    fun _ _ ↦ rfl⟩

end Abstract

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {m : ℕ}
  {F : Scheme.Modules (projectiveSpace R (m + 1))}

local notation "N" => (m + 1)
local notation "I" => Fin (m + 1 + 1)
local notation "P" => projectiveSpace R (m + 1)
local notation "S" => MvPolynomial I R
local notation "H" => projectiveGradedSectionPiece R N F
local notation "D" => ProjectiveGradedSections (R := R) (n := N) F

variable {A : Type u} [CommRing A] [Algebra R A] [Module.Finite R A]
  (ρ : A →+* End F)

local notation "X" => negativeTwistingSheaf R N
local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "𝒢" => projectiveGradedSectionGmodule (R := R) (n := N) (F := F)
local notation "E" => projectiveGradedSectionActionData (R := R) (n := N) (F := F)

private theorem polynomialGradeMem {R : Type u} [CommRing R] (ι : Type v) (d : ℕ)
    (x : MvPolynomial ι R) : x ∈ MvPolynomial.homogeneousSubmodule ι R d ↔
      x ∈ polynomialHomogeneousGrade R ι d := Iff.rfl

private theorem generatorDegrees_ge {lower : ℕ} (g : ProjectiveFiniteSectionGenerators (F := F) lower) :
    ∀ j : g.index, lower ≤ g.degree j := g.degree_le

set_option maxHeartbeats 350000 in
/-- Native negative twist generators yield a finite homogeneous section model stable
under the chosen coefficient algebra. -/
theorem exists_projectiveFiniteEquivariantGradedModel {lower : ℕ}
    (g : ProjectiveFiniteSectionGenerators (F := F) lower)
    (hρ : @postcompositionBaseCompatible R S A _ _ _ _ _ (Submodule R S) _ _
      𝒜 MvPolynomial.gradedAlgebra (P).Modules _ _ X F (𝒢) (E) ρ) :
    ∃ (M : FiniteGradedModule (polynomialHomogeneousGrade R I) lower) (f : M.obj →ₗ[S] D),
      Function.Injective f ∧
      (∀ d x, x ∈ M.grade d → f x ∈ projectiveGradedSectionGrade (R := R) (n := N) (F := F) d) ∧
      (∀ i, ∃ x ∈ M.grade (g.degree i), f x = DirectSum.of H (g.degree i) (g.sectionMap i)) ∧
      ∃ coefficientHom : A → FiniteGradedModule.Hom M M,
        ∀ (a : A) (x : M.obj), f ((coefficientHom a).toLinearMap x) = (E).action (ρ a) (f x) := by
  let gradeRing : GradedRing (polynomialHomogeneousGrade R I) := {}
  let witness := @finitePostcompositionGradedModel R S A _ _ _ _ _ _ (Submodule R S) _ _
    𝒜 MvPolynomial.gradedAlgebra (P).Modules _ _ X F (𝒢) (E) ρ
    (polynomialHomogeneousGrade R I) gradeRing (polynomialGradeMem (R := R) I)
    g.index g.finite g.degree g.sectionMap lower (generatorDegrees_ge g) hρ
  exact ⟨witness.val.gradedModule, witness.val.inclusion, witness.val.inclusion_injective,
    witness.property.1, witness.property.2.1, witness.val.coefficientHom, witness.property.2.2⟩

end QtSelection.Geometry.Canonical.ProjectiveSpace
