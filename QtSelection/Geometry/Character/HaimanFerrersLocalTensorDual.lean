import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Character.HaimanFerrersClosedStalkExt
import QtSelection.Geometry.Character.HaimanFerrersDualTransport
import QtSelection.Geometry.Character.HaimanFerrersProjectiveDuality

/-!
# The localized tensor dual from the canonical projective comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian MvPolynomial HomologicalComplex
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Canonical Canonical.ProjectiveSpace Cohomology MonomialChart.Atlas MonomialChart.Representable
open QtSelection.Algebra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

section

set_option maxHeartbeats 2000000

set_option quotPrecheck false
set_option hygiene false
local notation "A" => CoordinateRing K (ferrersWords E)
local notation "B" => reducedOrderedChartRing K E
local notation "T" => Localization.AtPrime p
local notation "D" => T ⊗[A] B
local notation "P" => projectiveSpace T (k + 1)
local notation "F" => haimanFerrersProjectiveDirectImage K E T
local notation "ρ" => haimanFerrersProjectiveDirectImageAlgebraAction K E T h
local notation "J" => ((k + 1 : ℕ) : ℤ)
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] {k : ℕ}
  (E : FerrersIndex.{u} ((k + 1) + 1)) (p : Ideal (CoordinateRing K (ferrersWords E))) [p.IsPrime]
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]
  (h : StructureComparisonIsIso (orderedNestedFirstToLarge K k))

/-- At a prime of the larger Ferrers chart the canonical projective
comparison gives the positive Ext vanishing and the equivariant dual line
used by the simultaneous flatness and punctual socle induction. -/
theorem haimanFerrersLocalTensorDual_of_equivariantTopDual {lower len : ℕ}
    {M : FiniteGradedModule (polynomialHomogeneousGrade T (Fin ((k + 1) + 1))) lower}
    (C : FiniteGradedFreeResolution M len)
    (a : polynomialResolutionTwistComplex (m := k) C ⟶ (ChainComplex.single₀ (P).Modules).obj F)
    [QuasiIso a] (hLower : (k + 1) + 1 ≤ lower)
    (eTop : (polynomialResolutionTwistDualComplex C).homology J ≅ F)
    (hLift : ∀ b : D, ∃ u : polynomialResolutionTwistComplex C ⟶ polynomialResolutionTwistComplex C,
      u ≫ a = a ≫ (ChainComplex.single₀ (P).Modules).map ((ρ) b).asHom ∧
      homologyMap (polynomialResolutionTwistDualMap C u) J ≫ eTop.hom = eTop.hom ≫ ((ρ) b).asHom) :
    (∀ n : ℕ, 0 < n → Subsingleton (Ext (primeTensorAlgebraModule A B p) (ModuleCat.of T T) n)) ∧
      HasEquivariantTensorExtZero A B p := by
  let g := extendNonpositiveCochainAugmentation a
  have hConcentrated := haimanFerrersTwistDualComplex_homology_isZero_of_ne K E p C g
  exact haimanFerrersExt_of_equivariantTopDual K E T h C a hLower hConcentrated eTop hLift

end

end QtSelection.Geometry.Character
