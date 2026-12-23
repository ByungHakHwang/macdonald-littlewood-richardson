import QtSelection.Geometry.AffineFamily.ResidualDeterminantCoinductionSmallerChartFamilyCongr
import QtSelection.Geometry.Character.OrderedChartCoinducedDeterminantClassifiedOverlap

/-!
# Coinduction comparison from the second ordered chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Canonical AffineFamily MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

set_option quotPrecheck false

set_option hygiene false
local notation "B" => CoordinateRing K (ferrersWords D)
local notation "C" => CoordinateRing K (ferrersWords E)
local notation "UD" => universalAffineFamily K (ferrersWords D) (by simp : _ = n)
local notation "UE" => universalAffineFamily K (ferrersWords E) (by simp : _ = n)
local notation "AD" => orderedChartFiberRing K D T
local notation "AE" => orderedChartFiberRing K E T
local notation "J[" G "]" => Dual T (⋀[T]^(n + 1) (Plane (R := T) ⧸ (G).ideal))
local notation "β" => orderedChartFiberOverlapEquiv K D E hn T h
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]
  {n : ℕ} (D E : FerrersIndex.{u} n) (hn : 0 < n) (T : Type u) [CommRing T]
  [Algebra K T] [Algebra (CoordinateRing K (ferrersWords D)) T]
  [Algebra (CoordinateRing K (ferrersWords E)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) T]
  [Flat (isospectralToHilbert K hn)]
  [Module.Projective (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Finite (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Projective (CoordinateRing K (ferrersWords E)) (reducedOrderedChartRing K E)]
  [Module.Finite (CoordinateRing K (ferrersWords E)) (reducedOrderedChartRing K E)]
  [Module.Finite T (orderedChartFiberRing K D T)] [Module.Projective T (orderedChartFiberRing K D T)]
  [Module.Finite T (orderedChartFiberRing K E T)] [Module.Projective T (orderedChartFiberRing K E T)]

variable (h : Spec.algebraMap (CoordinateRing K (ferrersWords D)) T ≫ ferrersChartInclusion K hn D =
    Spec.algebraMap (CoordinateRing K (ferrersWords E)) T ≫ ferrersChartInclusion K hn E)

/-- The comparison of coinduced evaluations, with the ordered algebra
and determinant functional given in the second chart's coordinates. -/
theorem orderedChartCoinducedDeterminant_overlap_eval_reverse_of_classification
    (hSocle : ∀ m ≤ n, punctualOrderedFiberSocleOneAt K m)
    (F F' : AffineFamily PlaneVar T n) (G G' : AffineFamily PlaneVar T (n + 1))
    (hF : F = F') (hG : G = G')
    (hD : (UD).baseChange (algebraMap B T) = F) (hE : (UE).baseChange (algebraMap C T) = F')
    (cD : G.ideal ≤ F.ideal) (cE : G'.ideal ≤ F'.ideal)
    (a b : AE) (ℓ : J[G']) (y : containmentKernel F G cD) :
    let eD := containmentSmallerChartDualEquiv F (UD) hD
      (reducedOrderedChartDeterminantDualEquiv_of_punctualSocle_le K D hn hSocle)
    let eE := containmentSmallerChartDualEquiv F' (UE) hE
      (reducedOrderedChartDeterminantDualEquiv_of_punctualSocle_le K E hn hSocle)
    ((containmentDeterminantCoinducedEquiv F' G' cE (AE) eE (a ⊗ₜ[T] ℓ)).eval b)
      (containmentKernelCongr cD cE hF hG y) =
    ((containmentDeterminantCoinducedEquiv F G cD (AD) eD
        ((β) a ⊗ₜ[T] familyDeterminantDualCongr G' G hG.symm ℓ)).eval ((β) b)) y := by
  intro eD eE
  let ℓ₀ := familyDeterminantDualCongr G' G hG.symm ℓ
  let evaluate (v : AE) (g : J[G']) (w : AE) : T :=
    ((containmentDeterminantCoinducedEquiv F' G' cE (AE) eE (v ⊗ₜ[T] g)).eval w)
      (containmentKernelCongr cD cE hF hG y)
  have hℓ : familyDeterminantDualCongr G G' hG ℓ₀ = ℓ := by
    change familyDeterminantDualCongr G G' hG (familyDeterminantDualCongr G' G hG.symm ℓ) = ℓ
    exact (familyDeterminantDualCongr_trans_apply hG.symm hG ℓ).trans
      (LinearMap.congr_fun (familyDeterminantDualCongr_refl G') ℓ)
  have forward := orderedChartCoinducedDeterminant_overlap_eval_of_classification K D E hn T h hSocle
    F F' G G' hF hG hD hE cD cE ((β) a) ((β) b) ℓ₀ y
  have hEval : evaluate ((β).symm ((β) a)) (familyDeterminantDualCongr G G' hG ℓ₀)
      ((β).symm ((β) b)) = evaluate a ℓ b := by
    rw [(β).symm_apply_apply, hℓ, (β).symm_apply_apply]
  exact hEval.symm.trans forward

end QtSelection.Geometry.Character
