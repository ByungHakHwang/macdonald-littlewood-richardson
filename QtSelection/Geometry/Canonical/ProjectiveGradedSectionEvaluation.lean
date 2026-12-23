import QtSelection.Algebra.GradedDirectSumModule
import QtSelection.Geometry.Canonical.ModuleFrameMorphismExt
import QtSelection.Geometry.Canonical.ProjectiveGradedSections
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistMorphism

/-!
# Evaluating homogeneous projective sections in the standard frames
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.GlueOfCocycle
open QtSelection.Algebra
open scoped DirectSum

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u


attribute [local instance] MvPolynomial.gradedAlgebra projectiveGradedPolynomialMonoid

private theorem moduleFamilyTransition_app {X : Scheme.{u}} (M : ℕ → X.Modules)
    {V : X.Opens} (t : ∀ d, Γ(M d, V)) {a b : ℕ} (h : a = b) :
    (gradedMorphismTransition M h).app V (t a) = t b := by
  subst b
  rw [gradedMorphismTransition, eqToHom_refl, Hom.id_app, ConcreteCategory.id_apply]

private theorem moduleFamilyPrecompose_eval_smul {X : Scheme.{u}} (M : ℕ → X.Modules)
    {N : X.Modules} {V : X.Opens} {E : ℕ → Type u}
    (μ : ∀ d e, E e → (M (d + e) ⟶ M d)) (t : ∀ d, Γ(M d, V))
    {d e : ℕ} (p : E e) (g : M d ⟶ N) (a : Γ(X, V))
    (h : (μ d e p).app V (t (d + e)) = a • t d) :
    moduleMorphismEvaluate (t (e + d)) (gradedMorphismPrecompose M μ p g) =
      a • moduleMorphismEvaluate (t d) g := by
  rw [gradedMorphismPrecompose, ← Category.assoc]
  apply moduleMorphismEvaluate_precompose_smul (t (e + d)) (t d) _ g a
  rw [Hom.comp_app, ConcreteCategory.comp_apply, moduleFamilyTransition_app, h]

private theorem moduleFamilyPrecompose_eval_smul_of_eq {X : Scheme.{u}} (M : ℕ → X.Modules)
    {N : X.Modules} {V : X.Opens} {E : ℕ → Type u}
    (μ : ∀ d e, E e → (M (d + e) ⟶ M d)) (t : ∀ d, Γ(M d, V))
    {d e : ℕ} (p : E e) (g : M d ⟶ N) (z : M (e + d) ⟶ N)
    (hz : z = gradedMorphismPrecompose M μ p g) (a : Γ(X, V))
    (h : (μ d e p).app V (t (d + e)) = a • t d) :
    moduleMorphismEvaluate (t (e + d)) z = a • moduleMorphismEvaluate (t d) g := by
  subst z
  exact moduleFamilyPrecompose_eval_smul M μ t p g a h

variable {R : Type u} [CommRing R] {m : ℕ}
  {F : Scheme.Modules (projectiveSpace R (m + 1))}

local notation "N" => (m + 1)
local notation "I" => Fin (m + 1 + 1)
local notation "P" => projectiveSpace R (m + 1)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "U" => standardOpen R N
local notation "C" => negativeTwistingCocycle R N
local notation "T" => negativeTwistingSheaf R N
local notation "H" => projectiveGradedSectionPiece R N F

private def negativeTwistStandardFrame (i : I) (d : ℕ) : Γ(T d, U i) :=
  glueFrame (C d) (ULift.up i)

local notation "frame" => negativeTwistStandardFrame (R := R) (m := m)

/-- Evaluation on the negative twist's frame of the chosen coordinate chart. -/
def projectiveGradedSectionEval (i : I) (d : ℕ) : H d →+ Γ(F, U i) :=
  @moduleMorphismEvaluate P (T d) F (U i) (frame i d)

private theorem negativeTwistMultiplication_frame_eval (d e : ℕ) (p : 𝒜 e) (i : I) :
    (negativeTwistMultiplication R N d e p).app (U i) (frame i (d + e)) =
      homogeneousRatioSection R N e p i • frame i d :=
  (cocycleMorphismFrameCoefficient_smul (C (d + e)) (C d)
    (negativeTwistMultiplication R N d e p) (ULift.up i)).symm.trans
    (congrArg (fun a : Γ(P, U i) ↦ a • frame i d)
      (negativeTwistMultiplication_frameCoefficient R m d e p (ULift.up i)))

-- The inferred equality retains the explicit module instances from the
-- generic evaluation lemma.

theorem projectiveGradedSectionEval_postcompose {d : ℕ} (s : H d)
    {G : Scheme.Modules (projectiveSpace R (m + 1))}
    (φ : F ⟶ G) (i : I) :
    projectiveGradedSectionEval (R := R) (m := m) (F := G) i d (s ≫ φ) =
      φ.val.app (op (U i)) (projectiveGradedSectionEval (R := R) (m := m) (F := F) i d s) :=
  @moduleMorphismEvaluate_postcompose P (T d) F G (U i) (frame i d) s φ

section AbstractChartFrame

/-- Frame evaluation and its homogeneous scalar ratios on a chart. -/
structure GradedChartFrameData {S O V : Type u} [CommRing S]
    {σ : Type u} [SetLike σ S] [AddSubmonoidClass σ S]
    (grades : ℕ → σ) [GradedRing grades] (J : ℕ → Type u)
    [∀ d, AddCommGroup (J d)] [DirectSum.Gmodule (fun j ↦ grades j) J]
    [AddCommMonoid V] [SMul O V] where
  evaluate : ∀ d, J d →+ V
  ratio : ∀ {e : ℕ}, grades e → O
  compatible : ∀ {e d : ℕ} (p : grades e) (s : J d),
    evaluate (e + d) (GradedMonoid.GSMul.smul (A := fun j ↦ grades j) (M := J) p s) =
      ratio p • evaluate d s

private theorem frameData_product {S O V Q : Type u} [CommRing S]
    {σ : Type u} [SetLike σ S] [AddSubmonoidClass σ S]
    (grades : ℕ → σ) [GradedRing grades] {J : ℕ → Type u}
    [∀ d, AddCommGroup (J d)] [DirectSum.Gmodule (fun j ↦ grades j) J]
    [AddCommMonoid V] [SMul O V] [AddCommMonoid Q] [Module S Q]
    (E : GradedChartFrameData (O := O) (V := V) grades J) :
    letI := externalGradedModule grades J
    ∀ (f : Q →ₗ[S] (⨁ d, J d)) (x : Q) {d e : ℕ} (p : grades e) (s : J d),
      f.toFun x = DirectSum.of J d s →
        E.evaluate (e + d) (f.toFun ((p : S) • x) (e + d)) =
          E.ratio p • E.evaluate d (f.toFun x d) := by
  let := externalGradedModule grades J
  intro f x d e p s h
  have hp := (f.map_smul' (p : S) x).trans
    ((congrArg (fun y : ⨁ d, J d ↦ (p : S) • y) h).trans (externalGradedModule_smul_of grades J p s))
  rw [hp, h, DirectSum.of_eq_same, DirectSum.of_eq_same]
  exact E.compatible p s

/-- For a graded linear map, its degree-wise evaluation inherits the
scalar law of the chart frame. -/
theorem gradedChartFrameScalarLaw {S O V Q : Type u} [CommRing S]
    {σ : Type u} [SetLike σ S] [AddSubmonoidClass σ S]
    (grades : ℕ → σ) [GradedRing grades] {J : ℕ → Type u}
    [∀ d, AddCommGroup (J d)] [DirectSum.Gmodule (fun j ↦ grades j) J]
    [AddCommMonoid V] [SMul O V] [AddCommMonoid Q] [Module S Q]
    (E : GradedChartFrameData (O := O) (V := V) grades J) (gradesQ : ℕ → AddSubmonoid Q) :
    letI := externalGradedModule grades J
    ∀ (f : Q →ₗ[S] (⨁ d, J d))
      (_hGrade : ∀ d x, x ∈ gradesQ d → ∃ s : J d, DirectSum.of J d s = f.toFun x)
      (value : ℕ → Q → V) (r : ∀ e, grades e → O),
        (∀ d x, value d x = (E.evaluate d).toFun (f.toFun x d)) →
        (∀ e p, E.ratio p = r e p) →
        ∀ {d e : ℕ} (x : Q), x ∈ gradesQ d → ∀ (p : grades e) {a : ℕ},
          e + d = a → value a ((p : S) • x) = r e p • value d x := by
  let := externalGradedModule grades J
  intro f hGrade value r hvalue hratio d e x hx p a ha
  subst a
  obtain ⟨s, hs⟩ := hGrade d x hx
  rw [hvalue (e + d), hvalue d, ← hratio]
  exact frameData_product grades E f x p s hs.symm

private def frameData_of_precompose {S : Type u} [CommRing S]
    {σ : Type u} [SetLike σ S] [AddSubmonoidClass σ S]
    (grades : ℕ → σ) [GradedRing grades] {X : Scheme.{u}}
    (L : ℕ → X.Modules) (Y : X.Modules) {W : X.Opens}
    [DirectSum.Gmodule (fun j ↦ grades j) (fun d ↦ L d ⟶ Y)]
    (μ : ∀ d e, grades e → (L (d + e) ⟶ L d))
    (t : ∀ d, Γ(L d, W))
    (hsmul : ∀ {e d : ℕ} (p : grades e) (s : L d ⟶ Y),
      GradedMonoid.GSMul.smul (A := fun j ↦ grades j) (M := fun d ↦ L d ⟶ Y) p s =
        gradedMorphismPrecompose L μ p s)
    (r : ∀ e : ℕ, grades e → Γ(X, W))
    (h : ∀ (d e : ℕ) (p : grades e), (μ d e p).app W (t (d + e)) = r e p • t d) :
    GradedChartFrameData (O := Γ(X, W)) (V := Γ(Y, W)) grades (fun d ↦ L d ⟶ Y) where
  evaluate d := moduleMorphismEvaluate (t d)
  ratio p := r _ p
  compatible {e d} p s :=
    @moduleFamilyPrecompose_eval_smul_of_eq X L Y W (fun j ↦ grades j) μ t d e p s
      (GradedMonoid.GSMul.smul (A := fun j ↦ grades j) (M := fun d ↦ L d ⟶ Y) p s)
      (hsmul p s) (r e p) (h d e p)

end AbstractChartFrame

local notation "S" => MvPolynomial I R
attribute [local instance] projectiveGradedPolynomialMonoid


private theorem projectiveGradedFrameScalar_is_precompose {e d : ℕ} (p : 𝒜 e) (s : H d) :
    letI := projectiveGradedSectionGmodule (R := R) (n := N) (F := F)
    GradedMonoid.GSMul.smul (A := fun j ↦ 𝒜 j) (M := H) p s =
      @gradedMorphismPrecompose (P).Modules _ T (fun j ↦ 𝒜 j)
        (negativeTwistMultiplication R N) e d p F s :=
  Eq.refl (@gradedMorphismPrecompose (P).Modules _ T (fun j ↦ 𝒜 j)
    (negativeTwistMultiplication R N) e d p F s)

/-- The actual standard frame evaluates negative twists and their polynomial scalars. -/
noncomputable def projectiveGradedChartFrameData (i : I) :
    @GradedChartFrameData S Γ(P, U i) Γ(F, U i) _ (Submodule R S) _ _ 𝒜 MvPolynomial.gradedAlgebra H _
      (projectiveGradedSectionGmodule (R := R) (n := N) (F := F)) _ _ :=
  @frameData_of_precompose S _ (Submodule R S) _ _ 𝒜 MvPolynomial.gradedAlgebra P T F (U i)
    (projectiveGradedSectionGmodule (R := R) (n := N) (F := F))
    (negativeTwistMultiplication R N) (frame i)
    (projectiveGradedFrameScalar_is_precompose (R := R) (m := m) (F := F))
    (fun e p ↦ homogeneousRatioSection R N e p i)
    (fun d e p ↦ negativeTwistMultiplication_frame_eval (R := R) (m := m) d e p i)


end QtSelection.Geometry.Canonical.ProjectiveSpace
