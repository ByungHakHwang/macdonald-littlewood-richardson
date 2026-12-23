import QtSelection.Geometry.Canonical.ProjectiveGradedChartLocalization
import QtSelection.Geometry.Canonical.ProjectiveSectionAnnihilation
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Injectivity of localized projective chart evaluation

A homogeneous section with zero chart value is killed by a power of the
coordinate inverted on that chart. For an injective graded polynomial map,
the corresponding numerator is then zero in the fraction module.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open QtSelection.Algebra ProjSpaceCech
open scoped DirectSum

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u v

set_option maxHeartbeats 110000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] MvPolynomial.gradedAlgebra projectiveGradedPolynomialMonoid
  GradedModule.acg GradedModule.modR
  GradedModule.Frac.setoid GradedModule.sec.instAddCommGroup GradedModule.sec.instModule

private theorem singletonFraction_zero_of_coord_pow_zero {R : Type u} [CommRing R] {n : ℕ}
    (D : GradedModule R n) (i : Fin (n + 1)) (q : D.Frac {i}) (e : ℕ)
    (h : (D.xMul i ^ e) q.num = 0) :
    GradedModule.sec.mk D {i} q = 0 := by
  let z : D.Frac {i} := ⟨0, fun _ _ ↦ rfl, 0, Submodule.zero_mem _⟩
  change GradedModule.sec.mk D {i} q = GradedModule.sec.mk D {i} z
  refine (GradedModule.sec_mk_eq D {i}).2 ⟨Pi.single i e, ?_, ?_⟩
  · intro j hj
    rw [Pi.single_eq_of_ne (by simpa only [Finset.mem_singleton] using hj)]
  · simpa only [z, add_zero, GradedModule.monMul_single, map_zero] using h

private theorem singletonFractionLinearMap_injective_of_coord_pow_zero
    {R : Type u} [CommRing R] {n : ℕ} (D : GradedModule R n) (i : Fin (n + 1))
    {V : Type u} [AddCommGroup V] [Module R V] (l : D.sec {i} →ₗ[R] V)
    (hzero : ∀ q : D.Frac {i}, l (GradedModule.sec.mk D {i} q) = 0 →
      ∃ e : ℕ, (D.xMul i ^ e) q.num = 0) :
    Function.Injective l := by
  apply (LinearMap.ker_eq_bot).1
  apply LinearMap.ker_eq_bot'.2
  rintro ⟨q⟩ hq
  obtain ⟨e, he⟩ := hzero q hq
  exact singletonFraction_zero_of_coord_pow_zero D i q e he

private theorem exists_power_eq_zero_of_comp {A Q σ : Type u} [CommRing A]
    [AddCommMonoid Q] [Module A Q] [SetLike σ A] [AddSubmonoidClass σ A]
    (grades : ℕ → σ) [GradedRing grades]
    {C : Type v} [Category.{u} C] [Preadditive C] (L : ℕ → C) (Y : C)
    [DirectSum.Gmodule (fun e ↦ grades e) (fun d ↦ L d ⟶ Y)]
    (μ : ∀ d e, grades e → (L (d + e) ⟶ L d))
    (hpre : ∀ {e d : ℕ} (p : grades e) (s : L d ⟶ Y),
      GradedMonoid.GSMul.smul (A := fun k ↦ grades k) (M := fun k ↦ L k ⟶ Y) p s =
        gradedMorphismPrecompose L μ p s) :
    letI := externalGradedModule grades (fun d ↦ L d ⟶ Y)
    ∀ (a : ℕ → A) (y : ℕ → Q) (x : Q), (∀ e, y e = a e • x) →
      ∀ (f : Q →ₗ[A] (⨁ d, (L d ⟶ Y))), Function.Injective f →
      ∀ {d : ℕ} (s : L d ⟶ Y), DirectSum.of (fun k ↦ L k ⟶ Y) d s = f x →
        (∃ (e : ℕ) (p : grades e), (p : A) = a e ∧ μ d e p ≫ s = 0) →
        ∃ e, y e = 0 := by
  let := externalGradedModule grades (fun d ↦ L d ⟶ Y)
  intro a y x hexp f hf d s hs h
  obtain ⟨e, p, hp, hcomp⟩ := h
  have hmul := hpre p s
  rw [gradedMorphismPrecompose, hcomp, Limits.comp_zero] at hmul
  have hkill : a e • DirectSum.of (fun k ↦ L k ⟶ Y) d s = 0 := by
    rw [← hp, externalGradedModule_smul_of grades (fun k ↦ L k ⟶ Y) p s, hmul,
      (DirectSum.of (fun k ↦ L k ⟶ Y) (e + d)).map_zero]
  refine ⟨e, (hexp e).trans (hf ?_)⟩
  exact (f.map_smul (a e) x).trans
    ((congrArg (a e • ·) hs.symm).trans (hkill.trans f.map_zero.symm))

private theorem exists_grade_frame_eval_eq_zero {Q V : Type u} (J : ℕ → Type u)
    [∀ d, AddCommGroup (J d)] [Zero V] (f : Q → ⨁ d, J d) (ev : ∀ d, J d → V)
    (g : ℕ → Q → V) (d : ℕ) (x : Q)
    (hgrade : f x ∈ externalGradedModuleGrade J d)
    (hframe : ∀ s, f x = DirectSum.of J d s → g d x = ev d s)
    {y : V} (hy : y = g d x) (hy0 : y = 0) :
    ∃ s : J d, DirectSum.of J d s = f x ∧ ev d s = 0 := by
  obtain ⟨s, hs⟩ := hgrade
  exact ⟨s, hs, (hframe s hs.symm).symm.trans (hy.symm.trans hy0)⟩

variable {R : Type u} [CommRing R] {m : ℕ}
  {F : Scheme.Modules (projectiveSpace R (m + 1))}

local notation "N" => (m + 1)
local notation "I" => Fin (m + 1 + 1)
local notation "S" => MvPolynomial I R
local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "P" => projectiveSpace R (m + 1)
local notation "U" => standardOpen R N
local notation "T" => negativeTwistingSheaf R N
local notation "H" => projectiveGradedSectionPiece R N F
local notation "evalH" => projectiveGradedSectionEval (R := R) (m := m) (F := F)

private theorem projectiveGradedScalar_is_precompose {e d : ℕ} (p : 𝒜 e) (s : H d) :
    letI := projectiveGradedSectionGmodule (R := R) (n := N) (F := F)
    GradedMonoid.GSMul.smul (A := fun j ↦ 𝒜 j) (M := H) p s =
      gradedMorphismPrecompose T (negativeTwistMultiplication R N) p s :=
  rfl

set_option quotPrecheck false
set_option hygiene false
local notation "G" => polynomialModuleForProj (n := N) M
set_option hygiene true

variable [F.IsQuasicoherent]

variable {lower : ℕ}
  (M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower)
  (f : @LinearMap (MvPolynomial (Fin (m + 1 + 1)) R) (MvPolynomial (Fin (m + 1 + 1)) R)
    inferInstance inferInstance (RingHom.id _) M.obj (⨁ d, projectiveGradedSectionPiece R (m + 1) F d)
    inferInstance inferInstance inferInstance
    (projectiveSectionPolynomialModule (R := R) (n := m + 1) (F := F)))
  (i : Fin (m + 1 + 1))
  (hProduct : ProjectiveGradedChartScalarCompatibility M f i)
  (hf : ∀ d x, x ∈ M.grade d → f x ∈
    projectiveGradedSectionGrade (R := R) (n := m + 1) (F := F) d)

private abbrev chartNumerator_has_zero_frame (q : (G).Frac {i})
    (hq : projectiveGradedChartEvaluationOfScalar M f i hProduct (GradedModule.sec.mk (G) {i} q) = 0) :=
  let d := ∑ j, q.denExp j
  let y : M.obj := q.num
  let hdeg : (∑ j, (q.denExp j : ℤ)) = (d : ℤ) := (Nat.cast_sum _ _).symm
  @exists_grade_frame_eval_eq_zero M.obj Γ(F, U i) H _ _ f.toFun
    (fun d ↦ (evalH i d).toFun)
    (projectiveGradedChartEvaluateNatDegree M f i) d y (hf d y (polynomialModuleFraction_num_mem_grade M q))
    (fun s hs ↦ @projectiveGradedChartEvaluateNatDegree_of_frame R _ m lower F M
      (projectiveSectionPolynomialModule (R := R) (n := N) (F := F)) f i d y s hs)
    _ (projectiveGradedChartEvaluationOfScalar_of_fraction_degree M f i hProduct q d hdeg) hq

private abbrev chartCoordPowerKillsOfSummand (hinj : Function.Injective f) {d : ℕ} (x : M.obj)
    (s : H d) (hs : DirectSum.of H d s = f x) (hs0 : evalH i d s = 0) :=
  @exists_power_eq_zero_of_comp S M.obj (Submodule R S) _ _ _ _ _ 𝒜 MvPolynomial.gradedAlgebra
    (P).Modules _ _ T F (projectiveGradedSectionGmodule (R := R) (n := N) (F := F))
    (negativeTwistMultiplication R N) (projectiveGradedScalar_is_precompose (R := R) (m := m) (F := F))
    (fun e ↦ (MvPolynomial.X i : S) ^ e) (fun e ↦ ((G).xMul i ^ e) x) x
    (fun e ↦ polynomialModuleCoordinate_pow_apply M i e x) f hinj d s hs
    (by
      obtain ⟨e, he⟩ := exists_coordinatePower_kills_negativeTwistMorphism R m s i hs0
      refine ⟨e, _, ?_, he⟩
      rfl)

include hf in
private theorem chartNumeratorKilled (hinj : Function.Injective f) (q : (G).Frac {i})
    (hq : projectiveGradedChartEvaluationOfScalar M f i hProduct (GradedModule.sec.mk (G) {i} q) = 0) :
    ∃ e : ℕ, ((G).xMul i ^ e) q.num = 0 := by
  obtain ⟨s, hs, hs0⟩ := chartNumerator_has_zero_frame M f i hProduct hf q hq
  exact chartCoordPowerKillsOfSummand M f i hinj q.num s hs hs0

include hf in
/-- An injective grading-preserving map gives injective localized chart evaluation. -/
theorem projectiveGradedChartEvaluationOfScalar_injective (hinj : Function.Injective f) :
    Function.Injective (projectiveGradedChartEvaluationOfScalar M f i hProduct) :=
  singletonFractionLinearMap_injective_of_coord_pow_zero (G) i _ (chartNumeratorKilled M f i hProduct hf hinj)

end QtSelection.Geometry.Canonical.ProjectiveSpace
