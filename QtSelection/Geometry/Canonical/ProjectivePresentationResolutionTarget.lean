import QtSelection.Algebra.FiniteGradedResolutionComparison
import QtSelection.Algebra.PolynomialFiniteGradedFreeResolution
import QtSelection.Geometry.Canonical.ProjectivePresentationCokernelSections
import QtSelection.Geometry.Canonical.ProjectivePresentationReindex
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# A native twist resolution from a projective presentation
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite ProjSpaceCech
open AlgebraicGeometry.ProjSpace Scheme.Modules
open AlgebraicCurves.Cohomology.Cech.Proofs
open OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra

universe u

set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000

variable {R : Type u} [CommRing R] {m lower r s length : ℕ}

local notation "G" => polynomialHomogeneousGrade R (Fin (m + 1 + 1))
local notation "D[" M "]" => polynomialModuleForProj (R := R) (n := m + 1) (lower := lower) M
local notation "H[" f "]" => polynomialModuleHomForProj (R := R) (n := m + 1) (lower := lower) f

attribute [local instance] MvPolynomial.gradedAlgebra

section Chosen

variable (a : Fin r → ℕ) (b : Fin s → ℕ)
  (ha : ∀ i, lower ≤ a i) (hb : ∀ j, lower ≤ b j)
  (hab : ∀ i j, a i ≤ b j)
  (p : ∀ i j, ProjectiveTwistMatrixEntry R m (b j) (a i))

local notation "Q₀" => FiniteGradedModule.shiftedFreeModule (ringGrade := G) a ha
local notation "b₀" => FiniteGradedModule.shiftedFreeModuleBasis (ringGrade := G) a ha
local notation "f" => projectivePresentationGradedMap a b ha hb hab p
local notation "q" => (f).cokernelProjection

variable (C : FiniteGradedFreeResolution (projectivePresentationGradedMap a b ha hb hab p).cokernel length)

private def resolutionPresentationLift :
    {l : FiniteGradedModule.Hom (C.term 0) Q₀ //
      ∀ x, (q).toLinearMap (l.toLinearMap x) = C.augmentation.toLinearMap x} := by
  letI : GradedRing G := {}
  exact FiniteGradedFreeResolution.liftThrough (C.homogeneousBasis 0) C.augmentation q fun i =>
    exists_homogeneous_preimage_of_surjective (Q₀).grade (f).cokernel.grade
      (q).toLinearMap (q).map_mem_grade (f).cokernelProjection_surjective
      (C.augmentation.map_mem_grade _ _ ((C.homogeneousBasis 0).mem_grade i))

local notation "ℓ" => (resolutionPresentationLift a b ha hb hab p C).val

variable {N : Scheme.Modules (projectiveSpace R (m + 1))}
  (g : projectiveTwistSheafBiproduct R m a ⟶ N)

/-- Lift the degree-zero free generators to the presentation matrix and
compose their negative twist morphisms with the actual quotient map. -/
def projectivePresentationTwistAugmentation : polynomialResolutionTwistTerm C 0 ⟶ N :=
  polynomialResolutionTwistSheafMap (ℓ) (C.homogeneousBasis 0) (b₀) ≫ g

private theorem resolutionPresentationLift_fraction (k : Fin (m + 1 + 1))
    (x : (D[C.term 0]).sec {k}) :
    (H[q]).secMap {k} ((H[ℓ]).secMap {k} x) =
      polynomialResolutionFractionAugmentation C {k} x := by
  obtain ⟨z, rfl⟩ := Quotient.exists_rep x
  simp only [polynomialResolutionFractionAugmentation]
  apply (GradedModule.sec_mk_eq _ _).mpr
  refine ⟨0, fun _ _ => rfl, ?_⟩
  have h := (resolutionPresentationLift a b ha hb hab p C).property z.num
  exact congrArg ((D[(f).cokernel]).monMul (0 + z.denExp)) h

variable [N.IsQuasicoherent] (h : projectiveTwistSheafMatrixMap R m b a p ≫ g = 0)
  (hc : IsColimit (CokernelCofork.ofπ g h))

include h hc in
/-- The native augmentation realizes the original graded augmentation
on every standard affine chart. -/
theorem nonempty_projectivePresentationTwistResolutionTarget :
    Nonempty (PolynomialResolutionSheafTarget C
      (projectivePresentationTwistAugmentation a b ha hb hab p C g)) := by
  choose E hE using exists_projectivePresentationCokernelSectionEquiv a b ha hb hab p g h hc
  refine ⟨⟨E, fun k x => ?_⟩⟩
  let U := coordinateIntersection R (m + 1) ({k} : Finset (Fin (m + 1 + 1)))
  let e := polynomialResolutionTwistSectionEquiv k (Finset.mem_singleton_self k) (C.homogeneousBasis 0)
  change g.app U ((polynomialResolutionTwistSheafMap (ℓ) (C.homogeneousBasis 0) (b₀)).app U (e x)) =
    E k (polynomialResolutionFractionAugmentation C {k} x)
  have he := polynomialResolutionTwistSheafMap_fraction_action k (Finset.mem_singleton_self k)
    (ℓ) (C.homogeneousBasis 0) (b₀) x
  exact (congrArg (fun y : Γ(projectiveTwistSheafBiproduct R m a, U) => g.app U y) he).trans
    ((hE k ((H[ℓ]).secMap {k} x)).symm.trans
      (congrArg (E k) (resolutionPresentationLift_fraction a b ha hb hab p C k x)))

end Chosen

/-- Over a regular local coefficient ring a finite homogeneous
presentation gives a bounded, actual negative twist resolution with
shifts above the same bound. -/
theorem exists_projectivePolynomialTwistResolution [IsRegularLocalRing R]
    (N : Scheme.Modules (projectiveSpace R (m + 1)))
    [N.IsQuasicoherent] (h : HasPolynomialTwistPresentation R m N lower) :
    ∃ (M : FiniteGradedModule G lower) (d : ℕ)
      (C : FiniteGradedFreeResolution M d) (g : polynomialResolutionTwistTerm C 0 ⟶ N),
      Nonempty (PolynomialResolutionSheafTarget C g) := by
  obtain ⟨r, s, a, b, p, g, ha, hb, hab, hZero, ⟨hc⟩⟩ :=
    hasPolynomialTwistPresentation_reindexFin R m h
  let f := projectivePresentationGradedMap a b ha hb hab p
  obtain ⟨d, ⟨C⟩⟩ := exists_polynomialFiniteGradedFreeResolution R (m + 1 + 1) f.cokernel
  exact ⟨f.cokernel, d, C, projectivePresentationTwistAugmentation a b ha hb hab p C g,
    nonempty_projectivePresentationTwistResolutionTarget a b ha hb hab p C g hZero hc⟩

end QtSelection.Geometry.Canonical.ProjectiveSpace
