import QtSelection.Geometry.Character.OrderedChartCoinducedDeterminantOverlap

/-!
# Native coinduction on independently classified ordered overlaps
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Canonical AffineFamily MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

set_option quotPrecheck false
set_option maxRecDepth 3000

private theorem ferrersChartFamily_baseChange_eq_chartFamily
    (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)
    (T : Type u) [CommRing T] [Algebra K T] [Algebra (CoordinateRing K (ferrersWords D)) T]
    [IsScalarTower K (CoordinateRing K (ferrersWords D)) T] :
    (universalAffineFamily K (ferrersWords D) (by simp : _ = n)).baseChange
      (algebraMap (CoordinateRing K (ferrersWords D)) T) =
    chartAffineFamily (n := n) (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords D)) T) (by simp) := by
  obtain ⟨i, hi⟩ := ferrersWords_hasOne hn D
  exact (chartAffineFamily_eq_baseChange (IsScalarTower.toAlgHom K _ T) (by simp) hi).symm

set_option hygiene false
local notation "B" => CoordinateRing K (ferrersWords D)
local notation "C" => CoordinateRing K (ferrersWords E)
local notation "UD" => universalAffineFamily K (ferrersWords D) (by simp : _ = n)
local notation "UE" => universalAffineFamily K (ferrersWords E) (by simp : _ = n)
local notation "AD" => orderedChartFiberRing K D T
local notation "AE" => orderedChartFiberRing K E T
local notation "i" => (orderedChartFiberOverlapEquiv K D E hn T h).symm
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

variable (h : Spec.algebraMap (CoordinateRing K (ferrersWords D)) T ≫ ferrersChartInclusion K hn D =
    Spec.algebraMap (CoordinateRing K (ferrersWords E)) T ≫ ferrersChartInclusion K hn E)

private theorem orderedChartRelativeDual_overlap_eval_of_classification
    (hSocle : ∀ m ≤ n, punctualOrderedFiberSocleOneAt K m)
    (F F' : AffineFamily PlaneVar T n) (hF : F = F')
    (hD : (UD).baseChange (algebraMap B T) = F) (hE : (UE).baseChange (algebraMap C T) = F')
    (l : Dual T (⋀[T]^n (Plane (R := T) ⧸ F.ideal))) (a : AD) :
    let eD := containmentSmallerChartDualEquiv F (UD) hD
      (reducedOrderedChartDeterminantDualEquiv_of_punctualSocle_le K D hn hSocle)
    let eE := containmentSmallerChartDualEquiv F' (UE) hE
      (reducedOrderedChartDeterminantDualEquiv_of_punctualSocle_le K E hn hSocle)
    (eE ((1 : AE) ⊗ₜ[T] familyDeterminantDualCongr F F' hF l)).eval ((i) a) =
      (eD ((1 : AD) ⊗ₜ[T] l)).eval a := by
  have hDClass := (ferrersChartFamily_baseChange_eq_chartFamily K D hn T).symm.trans hD
  have hEClass := (ferrersChartFamily_baseChange_eq_chartFamily K E hn T).symm.trans hE
  cases hDClass
  cases hEClass
  intro eD eE
  let u := orderedChartFiberOverlapEquiv K D E hn T h
  have h₀ := orderedChartCoefficientRelativeDualEquiv_overlap_eval K D E hn T h hSocle l (u.symm a)
  exact h₀.symm.trans (congrArg (fun z : AD ↦ (eD ((1 : AD) ⊗ₜ[T] l)).eval z)
    (u.apply_symm_apply a))

variable
  [Module.Finite T (orderedChartFiberRing K D T)] [Module.Projective T (orderedChartFiberRing K D T)]
  [Module.Finite T (orderedChartFiberRing K E T)] [Module.Projective T (orderedChartFiberRing K E T)]

/-- The ordered overlap comparison applies directly to the embedded smaller
families obtained from the two affine factorizations. -/
theorem orderedChartCoinducedDeterminant_overlap_eval_of_classification
    (hSocle : ∀ m ≤ n, punctualOrderedFiberSocleOneAt K m)
    (F F' : AffineFamily PlaneVar T n) (G G' : AffineFamily PlaneVar T (n + 1))
    (hF : F = F') (hG : G = G')
    (hD : (UD).baseChange (algebraMap B T) = F) (hE : (UE).baseChange (algebraMap C T) = F')
    (cD : G.ideal ≤ F.ideal) (cE : G'.ideal ≤ F'.ideal)
    (a b : AD) (l : Dual T (⋀[T]^(n + 1) (Plane (R := T) ⧸ G.ideal)))
    (x : containmentKernel F G cD) :
    let eD := containmentSmallerChartDualEquiv F (UD) hD
      (reducedOrderedChartDeterminantDualEquiv_of_punctualSocle_le K D hn hSocle)
    let eE := containmentSmallerChartDualEquiv F' (UE) hE
      (reducedOrderedChartDeterminantDualEquiv_of_punctualSocle_le K E hn hSocle)
    ((containmentDeterminantCoinducedEquiv F' G' cE (AE) eE
        ((i) a ⊗ₜ[T] familyDeterminantDualCongr G G' hG l)).eval ((i) b))
      (containmentKernelCongr cD cE hF hG x) =
    ((containmentDeterminantCoinducedEquiv F G cD (AD) eD (a ⊗ₜ[T] l)).eval b) x := by
  intro eD eE
  exact containmentDeterminantCoinducedEquiv_familyCongr_eval F F' G G' cD cE hF hG (i) eD eE
    (orderedChartRelativeDual_overlap_eval_of_classification K D E hn T h hSocle F F' hF hD hE) a b l x

end QtSelection.Geometry.Character
