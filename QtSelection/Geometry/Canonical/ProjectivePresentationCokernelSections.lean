import QtSelection.Geometry.Canonical.PolynomialResolutionSheafTarget
import QtSelection.Geometry.Canonical.ProjectivePresentationGradedMap
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Cohomology.AffineLinearCokernelSections

/-!
# Recognizing the graded cokernel on the actual projective charts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite ProjSpaceCech
open AlgebraicGeometry.ProjSpace Scheme.Modules
open AlgebraicCurves.Cohomology.Cech.Proofs
open OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra QtSelection.Geometry.Cohomology

universe u

set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

private theorem exists_cokernelSectionsEquiv {R V W Z : Type u} [CommRing R]
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [Module R V] [Module R W] [Module R Z] (q : V →ₗ[R] W) (g : V →ₗ[R] Z)
    (hq : Function.Surjective q) (hg : Function.Surjective g) (h : q.ker = g.ker) :
    ∃ e : W ≃ₗ[R] Z, ∀ x, e (q x) = g x :=
  ⟨(q.quotKerEquivOfSurjective hq).symm.trans
    ((Submodule.quotEquivOfEq _ _ h).trans (g.quotKerEquivOfSurjective hg)), fun x => by
    simp only [LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
      Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]⟩

private theorem cokernel_eq_ker_of_diagram
    {R A₁ A₂ A₃ B₁ B₂ B₃ : Type u} [CommRing R]
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
    [Module R A₁] [Module R A₂] [Module R A₃]
    [Module R B₁] [Module R B₂] [Module R B₃]
    (f : A₁ →ₗ[R] A₂) (q : A₂ →ₗ[R] A₃) (μ : B₁ →ₗ[R] B₂) (g : B₂ →ₗ[R] B₃)
    (e₁ : A₁ ≃ₗ[R] B₁) (e₀ : A₂ ≃ₗ[R] B₂)
    (ha : Function.Exact f q) (hb : Function.Exact μ g)
    (h : ∀ x, μ (e₁ x) = e₀ (f x)) :
    q.ker = (g.comp e₀.toLinearMap).ker := by
  apply SetLike.ext
  intro x
  change q x = 0 ↔ g (e₀ x) = 0
  rw [ha x, hb (e₀ x)]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨e₁ y, h y⟩
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz⟩ := e₁.surjective y
    refine ⟨z, e₀.injective ?_⟩
    rw [← h, hz, hy]

variable {R : Type u} [CommRing R] {m lower r s : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "G" => polynomialHomogeneousGrade R (Fin (m + 1 + 1))
local notation "P" => projectiveSpace R (m + 1)
local notation "π₀" => (𝟙 P) ≫ projectiveSpaceToSpec R (m + 1)
local notation "D[" M "]" => polynomialModuleForProj (R := R) (n := m + 1) (lower := lower) M
local notation "H[" f "]" => polynomialModuleHomForProj (R := R) (n := m + 1) (lower := lower) f

variable (a : Fin r → ℕ) (b : Fin s → ℕ)
  (ha : ∀ i, lower ≤ a i) (hb : ∀ j, lower ≤ b j)
  (hab : ∀ i j, a i ≤ b j)
  (p : ∀ i j, ProjectiveTwistMatrixEntry R m (b j) (a i))

local notation "Q₀" => FiniteGradedModule.shiftedFreeModule (ringGrade := G) a ha
local notation "Q₁" => FiniteGradedModule.shiftedFreeModule (ringGrade := G) b hb
local notation "b₀" => FiniteGradedModule.shiftedFreeModuleBasis (ringGrade := G) a ha
local notation "b₁" => FiniteGradedModule.shiftedFreeModuleBasis (ringGrade := G) b hb
local notation "f" => projectivePresentationGradedMap a b ha hb hab p
local notation "q" => (f).cokernelProjection
local notation "μ" => projectiveTwistSheafMatrixMap R m b a p

-- The chart notations name `k` and `g` before their binders. Without hygiene, these names
-- resolve at each use, and the notation commands do not elaborate `[N.IsQuasicoherent]`.
set_option hygiene false
local notation "U" => coordinateIntersection R (m + 1) ({k} : Finset (Fin (m + 1 + 1)))
local notation "ev" => schemeLinearSections (π₀) U
local notation "e₀" => polynomialResolutionTwistSectionEquiv k (Finset.mem_singleton_self k) (b₀)
local notation "e₁" => polynomialResolutionTwistSectionEquiv k (Finset.mem_singleton_self k) (b₁)
local notation "qₛ" => (H[q]).secMap {k}
local notation "fₛ" => (H[f]).secMap {k}
local notation "gₛ" => ((ev).map g).hom.comp (e₀).toLinearMap
set_option hygiene true

private theorem presentationSections_projection_surjective (k : Fin (m + 1 + 1)) :
    Function.Surjective qₛ :=
  GradedModule.Hom.secMap_surjective (H[q]) {k}
    (polynomialModuleHomForProj_surjective_grade (q) (f).cokernelProjection_surjective)

private theorem presentationSections_diagram (k : Fin (m + 1 + 1)) (x : (D[Q₁]).sec {k}) :
    ((ev).map μ).hom ((e₁) x) = (e₀) ((fₛ) x) := by
  change (μ).app U ((e₁) x) = (e₀) ((fₛ) x)
  have hMap := projectivePresentationGradedMap_twistSheafMap a b ha hb hab p
  refine (congrArg (fun ψ : projectiveTwistSheafBiproduct R m b ⟶
    projectiveTwistSheafBiproduct R m a => ψ.app U ((e₁) x)) hMap.symm).trans ?_
  exact polynomialResolutionTwistSheafMap_fraction_action k (Finset.mem_singleton_self k)
    (f) (b₁) (b₀) x

variable {N : Scheme.Modules (projectiveSpace R (m + 1))}
  [N.IsQuasicoherent]
  (g : projectiveTwistSheafBiproduct R m a ⟶ N)
  (h : projectiveTwistSheafMatrixMap R m b a p ≫ g = 0)
  (hc : IsColimit (CokernelCofork.ofπ g h))
  (k : Fin (m + 1 + 1))

include h hc in
/-- The polynomial cokernel on a standard affine chart is identified with the actual section
module of the presented sheaf. The comparison sends the fraction of a generator to its actual
image under the cokernel map. -/
theorem exists_projectivePresentationCokernelSectionEquiv :
    ∃ E : (D[(f).cokernel]).sec {k} ≃ₗ[R] sectionModuleOverBase (π₀) N U,
      ∀ x : (D[Q₀]).sec {k}, E ((qₛ) x) = g.app U ((e₀) x) := by
  have hS : Function.Exact ((ev).map μ).hom ((ev).map g).hom ∧
      Function.Surjective ((ev).map g).hom := by
    let S := ShortComplex.mk μ g h
    have : S.X₁.IsQuasicoherent := projectiveTwistSheafBiproduct_isQuasicoherent R m b
    have : S.X₂.IsQuasicoherent := projectiveTwistSheafBiproduct_isQuasicoherent R m a
    have : S.X₃.IsQuasicoherent := inferInstanceAs N.IsQuasicoherent
    exact schemeLinearSections_exact_surjective_of_cokernel (π₀) U
      (isAffineOpen_coordinateIntersection_singleton (R := R) (m := m) k) S hc
  have hf : Function.Exact fₛ qₛ :=
    GradedModule.Hom.secMap_exact (H[f]) (H[q]) {k}
      (polynomialModuleHomForProj_exact (f) (q) (f).cokernelProjection_exact)
  exact exists_cokernelSectionsEquiv qₛ gₛ
    (presentationSections_projection_surjective a b ha hb hab p k) (hS.2.comp (e₀).surjective)
    (cokernel_eq_ker_of_diagram fₛ qₛ ((ev).map μ).hom ((ev).map g).hom e₁ e₀ hf hS.1
      (presentationSections_diagram a b ha hb hab p k))

end QtSelection.Geometry.Canonical.ProjectiveSpace
