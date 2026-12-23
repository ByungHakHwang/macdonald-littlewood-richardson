import QtSelection.Geometry.Canonical.PolynomialResolutionSheafComplex
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Native sheaf augmentations detected by their fraction sections
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ProjSpaceCech Opposite
open AlgebraicGeometry.ProjSpace Scheme.Modules

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra QtSelection.Geometry.Cohomology

universe u

set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R] {m lower length : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "pDim" => (m + 1)
local notation "B" => (𝟙 (projectiveSpace R (m + 1))) ≫ projectiveSpaceToSpec R pDim
local notation "U[" k "]" => coordinateIntersection R pDim (Singleton.singleton k)

variable {M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower}
variable (P : FiniteGradedFreeResolution M length)
variable {N : (projectiveSpace R (m + 1)).Modules}
variable (a : polynomialResolutionTwistTerm P 0 ⟶ N)

local notation "D" => polynomialModuleForProj (R := R) (n := pDim) (lower := lower) M

/-- A native augmentation and section comparison on the standard affine
coordinate charts, realizing the given graded augmentation. -/
structure PolynomialResolutionSheafTarget where
  sectionEquiv (k : Fin (m + 1 + 1)) :
    (D).sec {k} ≃ₗ[R] sectionModuleOverBase (B) N (U[k])
  comm (k : Fin (m + 1 + 1)) (x : (polynomialModuleForProj (R := R) (n := pDim)
      (lower := lower) (P.term 0)).sec {k}) :
    a.app (U[k])
      (polynomialResolutionTwistSectionEquiv k (Finset.mem_singleton_self k) (P.homogeneousBasis 0) x) =
    sectionEquiv k (polynomialResolutionFractionAugmentation P {k} x)

namespace PolynomialResolutionSheafTarget

variable {P a}
variable (target : PolynomialResolutionSheafTarget P a)

include target

/-- The matching section maps form an exact pair on each standard affine
chart. -/
theorem exact_app (k : Fin (m + 1 + 1)) :
    Function.Exact ((polynomialResolutionTwistDifferential P 0).app (U[k])) (a.app (U[k])) :=
  functionExact_of_linearEquiv_diagram
    (polynomialResolutionTwistSectionEquiv k (Finset.mem_singleton_self k) (P.homogeneousBasis 1))
    (polynomialResolutionTwistSectionEquiv k (Finset.mem_singleton_self k) (P.homogeneousBasis 0))
    (target.sectionEquiv k)
    (polynomialResolutionTwistSheafMap_fraction_action k (Finset.mem_singleton_self k) _ _ _)
    (target.comm k) (polynomialResolutionFraction_exact_augmentation P {k})

/-- The augmentation is surjective on every standard affine chart. -/
theorem surjective_app (k : Fin (m + 1 + 1)) : Function.Surjective (a.app (U[k])) := by
  intro s
  obtain ⟨x, hx⟩ := (target.sectionEquiv k).surjective s
  obtain ⟨y, hy⟩ := polynomialResolutionFraction_augmentation_surjective P {k} x
  exact ⟨polynomialResolutionTwistSectionEquiv k (Finset.mem_singleton_self k) (P.homogeneousBasis 0) y,
    (target.comm k y).trans ((congrArg (target.sectionEquiv k) hy).trans hx)⟩

variable [N.IsQuasicoherent]

theorem comp_zero : polynomialResolutionTwistDifferential P 0 ≫ a = 0 := by
  apply schemeModule_hom_ext_of_affineCover_sections _ _ (fun k ↦ U[k])
    isAffineOpen_coordinateIntersection_singleton exists_mem_coordinateIntersection_singleton
  intro k
  ext x
  exact (target.exact_app k).apply_apply_eq_zero x

theorem exact : (ShortComplex.mk (polynomialResolutionTwistDifferential P 0) a target.comp_zero).Exact := by
  apply schemeModule_exact_of_affineCover_sections _ (fun k ↦ U[k])
    isAffineOpen_coordinateIntersection_singleton exists_mem_coordinateIntersection_singleton
  exact target.exact_app

theorem epi : Epi a :=
  schemeModule_epi_of_affineCover_sections _ (fun k ↦ U[k])
    isAffineOpen_coordinateIntersection_singleton exists_mem_coordinateIntersection_singleton target.surjective_app

/-- The native chain map resolving the actual sheaf given by the local
realization of the graded augmentation. -/
def chainMap : polynomialResolutionTwistComplex P ⟶ (ChainComplex.single₀ (projectiveSpace R (m + 1)).Modules).obj N :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨a, by
    rw [polynomialResolutionTwistComplex_d]
    exact target.comp_zero⟩

@[simp]
theorem chainMap_f_zero : target.chainMap.f 0 = a :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

instance chainMap_quasiIso : QuasiIso target.chainMap := ⟨fun i ↦ by
  cases i with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
    constructor
    · change (ShortComplex.mk ((polynomialResolutionTwistComplex P).d 1 0) (target.chainMap.f 0) _).Exact
      simpa only [polynomialResolutionTwistComplex_d, chainMap_f_zero] using target.exact
    · change Epi (target.chainMap.f 0)
      rw [chainMap_f_zero]
      exact target.epi
  | succ i =>
    rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _)]
    exact polynomialResolutionTwistComplex_exactAt_succ P i⟩

end PolynomialResolutionSheafTarget

end QtSelection.Geometry.Canonical.ProjectiveSpace
