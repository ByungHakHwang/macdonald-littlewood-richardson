import QtSelection.Geometry.Character.OrderedChartDeterminantDualAt

/-!
# Evaluation of the actual ordered determinant dual
-/

noncomputable section

open AlgebraicGeometry
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Canonical MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u


variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]
  {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)

local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "A" => reducedOrderedChartRing K D
local notation "L" => ⋀[Chart]^n (Plane (R := Chart) ⧸ orderedChartTautologicalIdeal K D)
local notation "θ" => reducedOrderedChartDeterminantAlternate K D hn

/-- The actual relative dual equivalence evaluates against the intrinsic
determinant of the product in the ordered algebra. -/
theorem reducedOrderedChartDeterminantDualEquiv_of_punctualSocle_le_eval
    [Flat (isospectralToHilbert K hn)] (hSocle : ∀ m ≤ n, punctualOrderedFiberSocleOneAt K m)
    (a b : A) (ℓ : Module.Dual Chart L) :
    (reducedOrderedChartDeterminantDualEquiv_of_punctualSocle_le K D hn hSocle
      (a ⊗ₜ[Chart] ℓ)).eval b = ℓ ((θ) (a * b)) :=
  determinantProductDual_tmul_apply (θ) a b ℓ

end QtSelection.Geometry.Character
