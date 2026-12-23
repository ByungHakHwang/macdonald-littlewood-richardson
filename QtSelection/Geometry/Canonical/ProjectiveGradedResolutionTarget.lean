import QtSelection.Geometry.Canonical.PolynomialResolutionSheafTarget
import QtSelection.Geometry.Canonical.ProjectiveGradedChartComposition
import QtSelection.Geometry.Canonical.ProjectiveGradedSheafAugmentation
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Native augmented resolutions of graded projective section models

When the chosen graded model realizes the original module sheaf on the
standard charts, the native twist resolution augments to that sheaf.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory Opposite ProjSpaceCech
open AlgebraicCurves.Cohomology.Cech.Proofs
open OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.Scheme.Modules

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra

universe u

set_option maxHeartbeats 400000

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {m lower len : ℕ}

local notation "N" => (m + 1)
local notation "I" => Fin (m + 1 + 1)
local notation "X" => projectiveSpace R (m + 1)
local notation "B" => (𝟙 X) ≫ projectiveSpaceToSpec R N
local notation "W[" i "]" => coordinateIntersection R N {i}
local notation "h[" i "]" => coordinateIntersection_le_standardOpen R N (Finset.mem_singleton_self i)

variable {F : Scheme.Modules (projectiveSpace R (m + 1))}
variable {M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower}
variable (P : FiniteGradedFreeResolution M len)

local notation "G" => polynomialModuleForProj (R := R) (n := N) (lower := lower) M

variable (f : M.obj →ₗ[MvPolynomial (Fin (m + 1 + 1)) R] ProjectiveGradedSections (R := R) (n := m + 1) F)
  (hProd : ∀ i : Fin (m + 1 + 1), ProjectiveGradedChartScalarCompatibility M f i)

private theorem sectionRestrictionOverBase_bijective_of_eq {Y : Scheme.{u}} (q : Y ⟶ Spec (.of R))
    (M' : Y.Modules) {V U' : Y.Opens} (e : V = U') (hVU : V ≤ U') :
    Function.Bijective (sectionRestrictionOverBase q M' hVU) := by
  subst U'
  have h : (homOfLE hVU).op = 𝟙 (op V) := Subsingleton.elim _ _
  change Function.Bijective (M'.presheaf.map (homOfLE hVU).op)
  rw [h, CategoryTheory.Functor.map_id]
  exact Function.bijective_id

variable (hEval : ∀ i : Fin (m + 1 + 1), Function.Bijective (projectiveGradedChartEvaluationOfScalar M f i (hProd i)))

/-- The degree-zero fractions are actual sections on each coordinate chart. -/
def projectiveGradedResolutionChartEquivOfScalar (i : I) :
    (G).sec {i} ≃ₗ[R] sectionModuleOverBase B F (W[i]) :=
  (LinearEquiv.ofBijective (projectiveGradedChartEvaluationOfScalar M f i (hProd i)) (hEval i)).trans
    (LinearEquiv.ofBijective (sectionRestrictionOverBase B F (h[i]))
      (sectionRestrictionOverBase_bijective_of_eq B F (coordinateIntersection_singleton i) (h[i])))

@[simp]
theorem projectiveGradedResolutionChartEquivOfScalar_apply (i : I) (x : (G).sec {i}) :
    projectiveGradedResolutionChartEquivOfScalar (M := M) f hProd hEval i x =
      F.presheaf.map (homOfLE (h[i])).op (projectiveGradedChartEvaluationOfScalar M f i (hProd i) x) := rfl

/-- The augmentation uses the sections supplied by the graded augmentation
of the homogeneous basis vectors in homological degree zero. -/
def projectiveGradedResolutionAugmentation : polynomialResolutionTwistTerm (m := m) P 0 ⟶ F :=
  projectiveGradedSheafAugmentation (f.comp P.augmentation.toLinearMap) (P.homogeneousBasis 0)

include hProd in
private theorem projectiveGradedChartScalarCompatibility_augmentation (i : I) :
    ProjectiveGradedChartScalarCompatibility (P.term 0) (f.comp P.augmentation.toLinearMap) i := by
  intro d e x hx p a ha
  change projectiveGradedChartEvaluateNatDegree M f i a (P.augmentation.toLinearMap (p.val • x)) =
    homogeneousRatioSection R N e p i •
      projectiveGradedChartEvaluateNatDegree M f i d (P.augmentation.toLinearMap x)
  rw [P.augmentation.toLinearMap.map_smul]
  exact hProd i (P.augmentation.toLinearMap x) (P.augmentation.map_mem_grade d x hx) p ha

/-- Comparison with bona fide chart fractions realizes the native
augmentation and consequently the whole finite twist resolution. -/
def projectiveGradedResolutionTargetOfScalar :
    PolynomialResolutionSheafTarget P (projectiveGradedResolutionAugmentation P f) where
  sectionEquiv := projectiveGradedResolutionChartEquivOfScalar (M := M) f hProd hEval
  comm i x := by
    have hAugProd : ProjectiveGradedChartScalarCompatibility (P.term 0) (f.comp P.augmentation.toLinearMap) i :=
      projectiveGradedChartScalarCompatibility_augmentation P f hProd i
    have hw := projectiveGradedSheafAugmentation_fraction_action_ofScalar
      (f.comp P.augmentation.toLinearMap) (P.homogeneousBasis 0)
      i hAugProd x
    have hcomp := projectiveGradedChartEvaluationOfScalar_comp M f i (hProd i) P.augmentation hAugProd x
    exact hw.trans (congrArg (F.presheaf.map (homOfLE (h[i])).op) hcomp.symm)

end QtSelection.Geometry.Canonical.ProjectiveSpace
