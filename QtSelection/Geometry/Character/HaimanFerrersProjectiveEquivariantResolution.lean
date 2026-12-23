import QtSelection.Geometry.Canonical.ProjectiveEquivariantFiniteResolution
import QtSelection.Geometry.Canonical.ProjectiveGradedSectionCoefficientAction
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Character.HaimanFerrersProjectiveCoefficient
import QtSelection.Geometry.Character.HaimanFerrersProjectiveLinearSections
import QtSelection.Geometry.Character.HaimanFerrersProjectiveResolution

/-!
# Equivariant twist resolutions of the localized Haiman direct image
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Canonical.ProjectiveSpace Cohomology MonomialChart.Atlas MonomialChart.Representable
open QtSelection.Algebra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 2300000

set_option quotPrecheck false
set_option hygiene false
local notation "A" => CoordinateRing K (ferrersWords E)
local notation "D" => T ⊗[A] reducedOrderedChartRing K E
local notation "P" => Canonical.projectiveSpace T (k + 1)
local notation "DirectImage" => haimanFerrersProjectiveDirectImage K E T
local notation "ρ" => haimanFerrersProjectiveDirectImageAlgebraAction K E T h
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K]
  {k : ℕ} (E : FerrersIndex.{u} ((k + 1) + 1))
  (T : Type u) [CommRing T] [Algebra K T]
  [Algebra (CoordinateRing K (ferrersWords E)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) T]
  [Flat (Spec.algebraMap (CoordinateRing K (ferrersWords E)) T)]
  (h : StructureComparisonIsIso (orderedNestedFirstToLarge K k))

private abbrev haimanFerrersProjectiveDirectImageAlgebraAction_graded
    (r : T) (x : DirectSum ℕ fun d ↦ (negativeTwistingSheaf T (k + 1) d ⟶ DirectImage)) :=
  projectiveGradedSectionEndHom_base_compat (R := T) (m := k) (F := DirectImage) (ρ)
    (fun t i y ↦ haimanFerrersProjectiveDirectImageAlgebraAction_base_app K E T h
      (ProjSpace.standardOpen T (k + 1) i) t y) r x

/-- The actual projective direct image has a bounded negative twist
resolution above any prescribed exponent. Each element of the localized
ordered algebra lifts to a chain map commuting with its actual action
on the direct image. -/
theorem exists_haimanFerrersProjectiveEquivariantTwistResolution [IsRegularLocalRing T]
    (lower : ℕ) :
    letI : (DirectImage).IsQuasicoherent := haimanFerrersProjectiveDirectImage_isQuasicoherent K E T
    ∃ (M : FiniteGradedModule (polynomialHomogeneousGrade T (Fin ((k + 1) + 1))) lower) (d : ℕ)
      (C : FiniteGradedFreeResolution M d) (a : polynomialResolutionTwistTerm C 0 ⟶ DirectImage)
      (target : PolynomialResolutionSheafTarget C a),
      QuasiIso target.chainMap ∧ ∀ b : D,
        ∃ u : polynomialResolutionTwistComplex (m := k) C ⟶ polynomialResolutionTwistComplex (m := k) C,
          u ≫ target.chainMap = target.chainMap ≫ (ChainComplex.single₀ (P).Modules).map ((ρ) b).asHom := by
  let : (DirectImage).IsQuasicoherent := haimanFerrersProjectiveDirectImage_isQuasicoherent K E T
  let : Module.Finite T (D) := haimanFerrersOrderedAlgebra_finite K E T
  obtain ⟨g⟩ := nonempty_projectiveFiniteSectionGenerators (R := T) (m := k) (F := DirectImage)
    (haimanFerrersProjectiveDirectImage_hasFiniteChartSections K E T) lower
  let hρ := haimanFerrersProjectiveDirectImageAlgebraAction_graded K E T h
  obtain ⟨M, f, hinj, hf, hlift, c, hComm⟩ :=
    exists_projectiveFiniteEquivariantGradedModel (R := T) (m := k) (F := DirectImage) (ρ) g hρ
  obtain ⟨d, ⟨C⟩⟩ := exists_polynomialFiniteGradedFreeResolution T ((k + 1) + 1) M
  obtain ⟨target, hEnd⟩ := exists_projectiveFiniteEquivariantResolutionTarget (R := T) (m := k)
    (F := DirectImage) g M f hf hinj hlift (ρ) c hComm C
  exact ⟨M, d, C, _, target, inferInstance, hEnd⟩

end QtSelection.Geometry.Character
