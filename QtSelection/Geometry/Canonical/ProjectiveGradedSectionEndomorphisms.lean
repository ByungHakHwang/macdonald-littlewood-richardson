import QtSelection.Algebra.GradedDirectSumEndomorphisms
import QtSelection.Geometry.Canonical.ProjectiveGradedSectionModule
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Endomorphism action on graded projective sections
-/

noncomputable section

open AlgebraicGeometry CategoryTheory QtSelection.Algebra
open scoped DirectSum

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u v w z

set_option quotPrecheck false

private abbrev morphismPostcompose {C : Type v} [Category.{w} C] [Preadditive C]
    (X F : C) := Module.toAddMonoidEnd (End F) (X ⟶ F)

private theorem morphismPostcompose_precompose {C : Type v} [Category.{w} C] [Preadditive C]
    (T : ℕ → C) {E : ℕ → Type z} (μ : ∀ d e, E e → (T (d + e) ⟶ T d))
    {F : C} (φ : End F) {i j : ℕ} (p : E i) (s : T j ⟶ F) :
    morphismPostcompose (T (i + j)) F φ (gradedMorphismPrecompose T μ p s) =
      gradedMorphismPrecompose T μ p (morphismPostcompose (T j) F φ s) := by
  change gradedMorphismPrecompose T μ p s ≫ φ.asHom = gradedMorphismPrecompose T μ p (s ≫ φ.asHom)
  simp only [gradedMorphismPrecompose, Category.assoc]

section AbstractPostcompose

variable {S : Type u} [CommRing S] {σ : Type v} [SetLike σ S] [AddSubmonoidClass σ S]
  (A : ℕ → σ) [GradedRing A] {C : Type w} [Category.{z} C] [Preadditive C]
  (T : ℕ → C) (F : C) (μ : ∀ d e, A e → (T (d + e) ⟶ T d))
  (g : DirectSum.Gmodule (fun i ↦ A i) (fun d ↦ T d ⟶ F))

local notation "H₀" => (fun d ↦ T d ⟶ F)

variable (hg : letI := g
    ∀ {i j : ℕ} (p : A i) (s : T j ⟶ F),
      GradedMonoid.GSMul.smul (A := fun i ↦ A i) (M := fun d ↦ T d ⟶ F) p s =
        gradedMorphismPrecompose T μ p s)

include hg in
private theorem gradedMorphismPostcompose_comm (φ : End F) {i j : ℕ} (p : A i) (s : H₀ j) :
    letI := g
    morphismPostcompose (T (i + j)) F φ
        (GradedMonoid.GSMul.smul (A := fun i ↦ A i) (M := H₀) p s) =
      GradedMonoid.GSMul.smul (A := fun i ↦ A i) (M := H₀) p
        (morphismPostcompose (T j) F φ s) := by
  let := g
  simp only [hg]
  exact morphismPostcompose_precompose T μ φ p s

private abbrev gradedMorphismPostcomposeEndHomType :=
  letI := g
  letI := externalGradedModule A H₀
  End F →+* Module.End S (⨁ i, H₀ i)

/-- A graded morphism module and its compatible degreewise postcomposition action. -/
structure GradedMorphismPostcomposeData (grading : DirectSum.Gmodule (fun i ↦ A i) H₀) where
  action : gradedMorphismPostcomposeEndHomType A T F grading
  action_of (φ : End F) (d : ℕ) (s : H₀ d) :
    action φ (DirectSum.of H₀ d s) = DirectSum.of H₀ d (s ≫ φ.asHom)

private def gradedMorphismPostcomposeData : GradedMorphismPostcomposeData A T F g where
  action :=
    letI := g
    externalGradedModuleEndHom A (fun d ↦ morphismPostcompose (T d) F)
      (gradedMorphismPostcompose_comm A T F μ g hg)
  action_of :=
    letI := g
    externalGradedModuleEndHom_apply_of A (fun d ↦ morphismPostcompose (T d) F)
      (gradedMorphismPostcompose_comm A T F μ g hg)

private theorem GradedMorphismPostcomposeData.mem_grade (B : GradedMorphismPostcomposeData A T F g)
    (φ : End F) {d : ℕ} {s : ⨁ i, H₀ i}
    (hs : s ∈ externalGradedModuleGrade H₀ d) :
    B.action φ s ∈ externalGradedModuleGrade H₀ d := by
  obtain ⟨t, rfl⟩ := hs
  exact ⟨t ≫ φ.asHom, (B.action_of φ d t).symm⟩

end AbstractPostcompose

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {n : ℕ}
  {F : Scheme.Modules (projectiveSpace R n)}

local notation "H" => projectiveGradedSectionPiece R n F
local notation "S" => MvPolynomial (Fin (n + 1)) R
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

local notation "T" => negativeTwistingSheaf R n
local notation "C" => (projectiveSpace R n).Modules

attribute [local instance] projectiveGradedPolynomialMonoid

local notation "G" => projectiveGradedSectionGmodule (R := R) (n := n) (F := F)
local notation "μ" => (fun d e p ↦ negativeTwistMultiplicationAddHom R n d e p)

private theorem projectiveGradedSectionScalar_isPrecompose {i j : ℕ} (p : 𝒜 i) (s : H j) :
    letI := G
    GradedMonoid.GSMul.smul (A := fun d ↦ 𝒜 d) (M := H) p s =
      @gradedMorphismPrecompose C _ T (fun d ↦ 𝒜 d) μ i j p F s :=
  Eq.refl (@gradedMorphismPrecompose C _ T (fun d ↦ 𝒜 d) μ i j p F s)

local notation "hG" => projectiveGradedSectionScalar_isPrecompose (R := R) (n := n) (F := F)

/-- Endomorphisms act on graded projective sections by postcomposition. The
polynomial module and its action use the same homogeneous multiplication. -/
def projectiveGradedSectionActionData :
    @GradedMorphismPostcomposeData S _ (Submodule R S) _ _ 𝒜 MvPolynomial.gradedAlgebra C _ _ T F G :=
  @gradedMorphismPostcomposeData S _ (Submodule R S) _ _ 𝒜 MvPolynomial.gradedAlgebra
    C _ _ T F μ G hG

end QtSelection.Geometry.Canonical.ProjectiveSpace
