import QtSelection.Geometry.AffineFamily.ResidualDeterminantCoinductionReclassifiedBaseChange
import QtSelection.Geometry.Character.OrderedChartDeterminantDualEvaluation
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedChartCanonicalPushforward
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberCoordinateNaturality

/-!
# Coefficient extension of the native determinant pairing on a nested chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character Representable QuadraticChart AffineFamily QtSelection.Algebra

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200
set_option maxHeartbeats 2200000

set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "B" => CoordinateRing K (ferrersWords D)
local notation "C" => reducedOrderedChartRing K D
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "q" => orderedNestedTensorChartBasePoint K k D E
local notation "q'" => (q) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1)
local notation "F" => nestedHilbertFirstFamily K (k + 1) ((k + 1) + 1) (q')
local notation "G" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) (q')
local notation "h" => nestedHilbert_affinePoint_containment K (k + 1) (q)
local notation "Det" => ModuleCat.of R
  (Dual R (⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (G).ideal)))
local notation "W" => ModuleCat.of R (Dual R (containmentKernel (F) (G) (h)))
local notation "A'" => orderedChartFiberRing K D T
local notation "e" => reducedOrderedChartDeterminantDualEquiv_of_punctualSocle_le K D hn hSocle
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- The smaller Ferrers family before extending to the nested chart. -/
def orderedCanonicalDualOriginalSmallerFamily : AffineFamily PlaneVar B (k + 1) :=
  chartAffineFamily (AlgHom.id K B) (by simp)

local notation "F₀" => orderedCanonicalDualOriginalSmallerFamily K k D

omit [Algebra ℚ K] [IsAlgClosed K] [Flat (isospectralToHilbert K hn)] in
private theorem orderedCanonicalDualOriginalSmallerFamily_baseChange :
    (F₀).baseChange (algebraMap B R) = F := by
  have ha : q' = nestedChartAmbientPoint K D E hn hm (AlgHom.id K R) :=
    Category.assoc _ _ _
  rw [ha]
  exact (nestedChartFirstFamily_eq_baseChange K D E hn).symm

variable (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)
  (T : Type u) [CommRing T]
  [bT : Algebra (CoordinateRing K (ferrersWords D)) T]
  (u : nestedChartRing K D E →ₐ[CoordinateRing K (ferrersWords D)] T)

variable [Module.Finite (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Projective (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Finite T (orderedChartFiberRing K D T)] [Module.Projective T (orderedChartFiberRing K D T)]

section Pairing

variable (FT : AffineFamily PlaneVar T (k + 1)) (GT : AffineFamily PlaneVar T ((k + 1) + 1))
  (hFT : ((orderedCanonicalDualOriginalSmallerFamily K k D).baseChange
    (algebraMap (CoordinateRing K (ferrersWords D)) T)) = FT)
  (hT : GT.ideal ≤ FT.ideal)

/-- The coinduced determinant pairing over the coefficients of a refined chart. -/
def orderedCanonicalDualChartCoefficientEquiv :
    ((A') ⊗[T] Dual T (⋀[T]^((k + 1) + 1) (MvPolynomial PlaneVar T ⧸ GT.ideal))) ≃ₗ[A']
      AffineCoinduced T (A') (Dual T (containmentKernel FT GT hT)) :=
  containmentDeterminantCoinducedEquiv FT GT hT (A')
    (containmentSmallerChartDualEquiv FT (F₀) hFT (e))

end Pairing

include u in
/-- A native coinduction value for the actual nested Ferrers chart extends
to its corresponding coinduction value over any coefficient algebra. The ring map `r` is
the coefficient map `u`, and `z` is the pure tensor, in the spelling of the caller. -/
theorem orderedCanonicalDualChart_coinduced_eval_baseChange
    {r : R →+* T} (hr : u.toRingHom = r)
    (FT : AffineFamily PlaneVar T (k + 1)) (GT : AffineFamily PlaneVar T ((k + 1) + 1))
    (hFT : (F).baseChange r = FT) (hFT₀ : (F₀).baseChange (algebraMap B T) = FT)
    (hGT : (G).baseChange r = GT) (hT : GT.ideal ≤ FT.ideal) (a b : A) (l : Det)
    {z : (A) ⊗[R] Det} (hz : z = a ⊗ₜ[R] l) :
    letI : Algebra R T := r.toAlgebra
    let c := orderedCanonicalDualChartCoefficientEquiv K k D hSocle T FT GT hFT₀ hT
    let i := orderedChartFiberCoefficientHom K D R T u
    let v := (familyDeterminantCoefficientMapOfEq_isBaseChange (G) GT hGT).toDual
    let w := (containmentKernelCoefficientMapOfEq_isBaseChange (h) hT hFT hGT).toDual
    (c (i a ⊗ₜ[T] v l)).eval (i b) =
      w ((affineDualProjectionToCoinduced R A (W)
        (orderedNestedTensorChartDeterminantEquiv K k D E hSocle z)).eval b) := by
  subst hr hz
  let rT : Algebra R T := u.toRingHom.toAlgebra
  let : @IsScalarTower B R T (nestedChartSmallerCoeffAlgebra K D E).toSMul rT.toSMul bT.toSMul :=
    IsScalarTower.of_algHom u
  let : Module.Finite R A := orderedChartFiberRing_finite K D R hn
  let : Module.Projective R A := orderedNestedTensorChart_projective K k D E
  let θ := reducedOrderedChartDeterminantAlternate K D hn
  have he (l₀ : Dual B (⋀[B]^(k + 1) (MvPolynomial PlaneVar B ⧸ (F₀).ideal))) (a₀ : C) :
      ((e) ((1 : C) ⊗ₜ[B] l₀)).eval a₀ = l₀ (θ a₀) := by
    rw [reducedOrderedChartDeterminantDualEquiv_of_punctualSocle_le_eval, one_mul]
  exact containmentDeterminantCoinducedEquiv_reclassified_smaller_chart_coefficient (F₀) (F) (G) (h)
    (orderedCanonicalDualOriginalSmallerFamily_baseChange K k D E) FT GT hFT hFT₀ hGT hT
    (e) θ he a b l

end QtSelection.Geometry.MonomialChart.Atlas
