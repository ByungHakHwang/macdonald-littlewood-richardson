import QtSelection.Geometry.Canonical.GradedFractionExactness
import QtSelection.Geometry.Canonical.ProjectiveGradedChartLocalization
import QtSelection.Geometry.Canonical.ProjectiveGradedSectionEndomorphisms
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Equivariance of localized projective section modules

On a standard chart, acting on a graded numerator and evaluating the
result agrees with the corresponding sheaf endomorphism on sections.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory Opposite ProjSpaceCech
open AlgebraicGeometry.Scheme.Modules
open scoped DirectSum

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra

universe u w z

set_option maxHeartbeats 180000

private theorem eval_component_afterPostcompose {C : Type w}
    [Category.{z} C] [Preadditive C] (T : ℕ → C) (F : C) (φ : End F)
    (a : (⨁ d, T d ⟶ F) →+ (⨁ d, T d ⟶ F))
    (ha : ∀ d s, a (DirectSum.of (fun d ↦ T d ⟶ F) d s) =
      DirectSum.of (fun d ↦ T d ⟶ F) d (s ≫ φ.asHom))
    (x : ⨁ d, T d ⟶ F) (d : ℕ) : (a x) d = x d ≫ φ.asHom := by
  let ρ (j : ℕ) : (T j ⟶ F) →+ (T j ⟶ F) := Preadditive.rightComp (T j) φ.asHom
  have hmap : a = DirectSum.map ρ := by
    apply DirectSum.addHom_ext
    intro j s
    exact (ha j s).trans (DirectSum.map_of ρ j s).symm
  rw [hmap]
  exact DirectSum.map_apply ρ d x

private theorem fraction_eval_naturality {R : Type u} [CommRing R] {n : ℕ}
    (D : GradedModule R n) (i : Fin (n + 1)) (a : D.Hom D) {V : Type w}
    (g : D.sec {i} → V) (post : V → V) (v : ℕ → D.M → V)
    (heval : ∀ q : D.Frac {i}, g (GradedModule.sec.mk D {i} q) = v (∑ j, q.denExp j) q.num)
    (hnum : ∀ d b, v d (a.toLinearMap b) = post (v d b))
    (x : D.sec {i}) : g (a.secMap {i} x) = post (g x) := by
  obtain ⟨q⟩ := x
  let q' : D.Frac {i} := ⟨q.denExp, q.hden, a.toLinearMap q.num, a.mem_grade _ _ q.hnum⟩
  exact (congrArg g (GradedModule.Hom.secMap_mk a {i} q)).trans
    ((heval q').trans ((hnum _ q.num).trans (congrArg post (heval q).symm)))

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {m lower : ℕ}
  {F : Scheme.Modules (projectiveSpace R (m + 1))}

local notation "I" => Fin (m + 1 + 1)
local notation "U" => standardOpen R (m + 1)
local notation "S" => ProjectiveGradedSections (R := R) (n := m + 1) F

variable (M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower)
  (f : M.obj →ₗ[MvPolynomial (Fin (m + 1 + 1)) R] ProjectiveGradedSections (R := R) (n := m + 1) F)

local notation "G" => polynomialModuleForProj (R := R) (n := m + 1) (lower := lower) M

private theorem degree_eval_naturality (i : I) (a : FiniteGradedModule.Hom M M)
    (φ : End F) (h : ∀ x, f (a.toLinearMap x) =
      (projectiveGradedSectionActionData (R := R) (n := m + 1) (F := F)).action φ (f x))
    (d : ℕ) (b : M.obj) :
    projectiveGradedChartEvaluateNatDegree M f i d (a.toLinearMap b) =
      φ.asHom.val.app (op (U i)) (projectiveGradedChartEvaluateNatDegree M f i d b) := by
  let ev := projectiveGradedSectionEval (R := R) (m := m) (F := F) i d
  let act := projectiveGradedSectionActionData (R := R) (n := m + 1) (F := F)
  let T := negativeTwistingSheaf R (m + 1)
  exact (congrArg (fun w : S ↦ ev.toFun (w d)) (h b)).trans
    ((congrArg ev.toFun (eval_component_afterPostcompose T F φ
      (act.action φ).toAddMonoidHom (act.action_of φ) (f b) d)).trans
        (projectiveGradedSectionEval_postcompose (R := R) (m := m) (F := F)
          ((f b) d) φ.asHom i))

/-- Evaluation in the frame intertwines graded and geometric postcomposition. -/
theorem projectiveGradedChartEvaluationOfScalar_postcompose (i : I)
    (hProduct : ProjectiveGradedChartScalarCompatibility M f i) (a : FiniteGradedModule.Hom M M)
    (φ : End F) (h : ∀ x, f (a.toLinearMap x) =
      (projectiveGradedSectionActionData (R := R) (n := m + 1) (F := F)).action φ (f x))
    (x : (G).sec {i}) :
    projectiveGradedChartEvaluationOfScalar M f i hProduct
        ((polynomialModuleHomForProj (R := R) (n := m + 1) (lower := lower) a).secMap {i} x) =
      φ.asHom.val.app (op (U i)) (projectiveGradedChartEvaluationOfScalar M f i hProduct x) :=
  fraction_eval_naturality G i (polynomialModuleHomForProj a)
    (projectiveGradedChartEvaluationOfScalar M f i hProduct).toFun
    (φ.asHom.val.app (op (U i)))
    (projectiveGradedChartEvaluateNatDegree M f i)
    (fun q ↦ projectiveGradedChartEvaluationOfScalar_of_fraction_degree M f i hProduct q _
      (Nat.cast_sum _ _).symm)
    (degree_eval_naturality M f i a φ h) x

end QtSelection.Geometry.Canonical.ProjectiveSpace
