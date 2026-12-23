import QtSelection.Geometry.AffineFamily.SmallerChartDeterminantDualFunctional
import QtSelection.Geometry.Character.OrderedChartDeterminantAlternateCoefficient
import QtSelection.Geometry.Character.OrderedChartDeterminantDualEvaluation
import QtSelection.Geometry.Character.OrderedChartDeterminantPairingOverlap

/-!
# The smaller relative dual in actual ordered affine coefficients
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Canonical MonomialChart.Atlas MonomialChart.Representable QuadraticChart AffineFamily

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option hygiene false
local notation "B" => CoordinateRing K (ferrersWords D)
local notation "C" => reducedOrderedChartRing K D
local notation "O" => orderedChartFiberRing K D T
local notation "φ" => IsScalarTower.toAlgHom K B T
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]
  {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)
  (T : Type u) [CommRing T] [Algebra K T]
  [Algebra (CoordinateRing K (ferrersWords D)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) T]

private def orderedChartOriginalTautologicalFamily : AffineFamily PlaneVar B n :=
  chartAffineFamily (AlgHom.id K B) (by simp)

private def orderedChartCoefficientTautologicalFamily : AffineFamily PlaneVar T n :=
  chartAffineFamily (φ) (by simp)

local notation "F₀" => orderedChartOriginalTautologicalFamily K D
local notation "F" => orderedChartCoefficientTautologicalFamily K D T
local notation "L₀" => ⋀[B]^n (Plane (R := B) ⧸ (F₀).ideal)
local notation "L" => ⋀[T]^n (Plane (R := T) ⧸ (F).ideal)

omit [Algebra ℚ K] [IsAlgClosed K] in
include hn in
private theorem orderedChartTautologicalFamily_coeff_eq : (F₀).baseChange (algebraMap B T) = F := by
  obtain ⟨i, hi⟩ := ferrersWords_hasOne hn D
  exact (chartAffineFamily_eq_baseChange (φ) (by simp) hi).symm

/-- The canonical scalar-valued alternation on the smaller ordered chart. -/
def reducedOrderedChartDescendedAlternate : C →ₗ[B] B := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  exact Classical.choose (reducedOrderedChart_alternate_descends_charZero K D hn)

theorem reducedOrderedChartDescendedAlternate_comp :
    (reducedOrderedChartDescendedAlternate K D hn).comp
      (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  exact Classical.choose_spec (reducedOrderedChart_alternate_descends_charZero K D hn)

variable [Flat (isospectralToHilbert K hn)]
  [Module.Projective (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Finite (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  (hSocle : ∀ m ≤ n, punctualOrderedFiberSocleOneAt K m)

/-- The smaller ordered relative dual over any coefficient algebra, using
the original Haiman relative-dual equivalence on the Ferrers chart. -/
def orderedChartCoefficientRelativeDualEquiv :
    (O ⊗[T] Dual T L) ≃ₗ[O] affineAlgebraDual T O :=
  containmentSmallerChartDualEquiv (F) (F₀) (orderedChartTautologicalFamily_coeff_eq K D hn T)
    (reducedOrderedChartDeterminantDualEquiv_of_punctualSocle_le K D hn hSocle)

/-- Its evaluation is the intrinsic determinant-valued alternation,
transported in the affine coefficient family. -/
theorem orderedChartCoefficientRelativeDualEquiv_eval (ℓ : Dual T L) (x : O) :
    (orderedChartCoefficientRelativeDualEquiv K D hn T hSocle ((1 : O) ⊗ₜ[T] ℓ)).eval x =
      ℓ (orderedChartDeterminantAlternateInFrame K D T (reducedOrderedChartDescendedAlternate K D hn) x) := by
  let h := orderedChartTautologicalFamily_coeff_eq K D hn T
  let θ := reducedOrderedChartDeterminantAlternate K D hn
  let e := reducedOrderedChartDeterminantDualEquiv_of_punctualSocle_le K D hn hSocle
  let a := reducedOrderedChartDescendedAlternate K D hn
  let b := orderedChartDeterminantAlternateInFrame K D T a
  let d := containmentSmallerChartDeterminantEquiv (F₀) (F) h
  have he (l : Dual B L₀) (x : C) : (e ((1 : C) ⊗ₜ[B] l)).eval x = l (θ x) := by
    rw [reducedOrderedChartDeterminantDualEquiv_of_punctualSocle_le_eval, one_mul]
  have hMap : d.toLinearMap ∘ₗ θ.baseChange T = b := by
    apply (TensorProduct.isBaseChange B C T).algHom_ext
    intro u
    change d (θ.baseChange T ((1 : T) ⊗ₜ[B] u)) = b ((1 : T) ⊗ₜ[B] u)
    rw [LinearMap.baseChange_tmul]
    have h₁ := containmentSmallerChartDeterminantEquiv_tmul_one (F₀) (F) h (θ u)
    have h₂ := orderedChartDeterminantAlternateInFrame_coefficient K D T hn a
      (reducedOrderedChartDescendedAlternate_comp K D hn) u
    exact h₁.trans h₂.symm
  exact (containmentSmallerChartDualEquiv_eval_of_functional (F₀) (F) h e θ he ℓ x).trans
    (congrArg ℓ (LinearMap.congr_fun hMap x))

end QtSelection.Geometry.Character
