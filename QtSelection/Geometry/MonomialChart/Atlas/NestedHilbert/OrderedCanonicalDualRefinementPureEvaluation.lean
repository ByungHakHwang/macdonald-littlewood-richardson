import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualRefinementSection
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualChartCoefficient
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberCoordinateNaturality

/-!
# Native coinduction in the actual affine refinement
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily Canonical Character Representable QuadraticChart

universe u

set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3400

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "Z" => orderedNestedFirstScheme K k
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "p" => orderedNestedFirstToNested K k
local notation "P" => (Scheme.Modules.pushforward p).obj (SheafOfModules.unit (Z).ringCatSheaf)
local notation "ω" => nestedHilbertCanonicalSheaf K (k + 1)
local notation "G" => orderedNestedLargerDeterminantDirectImage K k
local notation "F" => schemeModuleDualTensorInternalHomMap (P) (ω)
local notation "q₀" => orderedNestedTensorChartBasePoint K k D E
local notation "Q₂" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1)
  ((q₀) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
local notation "H" => ModuleCat.of R (Dual R (⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (Q₂).ideal)))
local notation "B" => CoordinateRing K (ferrersWords D)

-- These notations name later binders. Without hygiene, these names resolve at each use,
-- and the notation commands do not elaborate the open immersion binder.
set_option hygiene false
local notation "q" => Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (j)
local notation "hq" => nestedResidualRefinement_overBase K D E hn f
local notation "C" => chartAffineOpenCanonicalActualEquiv K D E hDE ix hs hn f hf
local notation "Cω" => nestedCanonicalResidualAffineSectionCoordinates K T (q) (hq) (C)
local notation "FT" => nestedHilbertFirstFamily K (k + 1) ((k + 1) + 1)
  ((q) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
local notation "GT" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1)
  ((q) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
local notation "cT" => nestedHilbert_affinePoint_containment K (k + 1) (q)
local notation "hFT" => nestedChartRefinement_smallFamily K D E hn f
local notation "i" => orderedChartFiberCoefficientHom K D R T u
local notation "d" => orderedCanonicalDualChartCoefficientEquiv K k D hSocle T (FT) (GT) hS (cT)
set_option hygiene true

variable {T : Type u} [CommRing T] [Algebra K T]
  (f : CommRingAlgHom K (nestedChartRing K D E) T)
  [IsOpenImmersion (Spec.map (CommRingCat.ofHom f.toRingHom))]
  (hf : f.toRingHom.FormallyEtale)
  (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin (k + 1))) ≃ ULift.{u} (Fin ((k + 1) + 1)))
  (hs : ∀ t : ULift.{u} (Fin (k + 1)), ferrersWords E (ix (some t)) = ferrersWords D t)

variable (U : (Spec (CommRingCat.of (nestedChartRing K D E))).Opens)
  (V : (nestedHilbertScheme K (k + 1) ((k + 1) + 1)).Opens)
  (hUV : nestedChartToGlobal K D E (Nat.succ_pos k) (Nat.succ_pos (k + 1)) ''ᵁ U = V)
  (hV : (Spec.map (CommRingCat.ofHom f.toRingHom) ≫
    nestedChartToGlobal K D E (Nat.succ_pos k) (Nat.succ_pos (k + 1))).opensRange = V)

variable [Algebra (CoordinateRing K (ferrersWords D)) T]
  [Module.Finite (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Projective (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Finite T (orderedChartFiberRing K D T)] [Module.Projective T (orderedChartFiberRing K D T)]
  (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)

/-- The normalized inverse on a pure determinant tensor and a coefficient
section has exactly the native coinduction value of the two refined inputs. The
algebra structure, the coefficient map `u` over the smaller chart and the family
identities are variables, so each caller keeps its own spelling. -/
theorem orderedCanonicalDualNormalizedChartIso_inv_refinement_eval_tmul
    [aT : Algebra R T] (hAlg : algebraMap R T = f.toRingHom)
    (u : R →ₐ[B] T) (hu : u.toRingHom = f.toRingHom)
    (hS : (orderedCanonicalDualOriginalSmallerFamily K k D).baseChange (algebraMap B T) = FT)
    (hL : (Q₂).baseChange (algebraMap R T) = GT)
    (hle : V ≤ (j).opensRange) (a x : A) (l : H) (z₀ : Γ(G, V)) (x₀ : Γ(P, V))
    (hz : z₀ = (G).presheaf.map (eqToHom hUV.symm).op
      (orderedCanonicalDualChartDeterminantGenerator K k D E U (a ⊗ₜ[R] l)))
    (hx : x₀ = (P).presheaf.map (eqToHom hUV.symm).op
      (orderedCanonicalDualChartAlgebraGenerator K k D E U x)) :
    let t := orderedCanonicalDualNormalizedChartIso K k D E hDE ix hs hSocle
    let s := moduleMorphismOnOpen (j).opensRange (moduleIsoOnChartImage j t).inv hle z₀
    let e := schemeModuleInternalHomSectionEval (P) (ω) V ((F).app V s) x₀
    (Cω).hom ((ω).presheaf.map (eqToHom hV).op e) =
      ((d) ((i) a ⊗ₜ[T]
        (familyDeterminantCoefficientMapOfEq_isBaseChange (Q₂) (GT) hL).toDual l)).eval
          ((i) x) := by
  obtain rfl : aT = f.toRingHom.toAlgebra := Algebra.algebra_ext _ _ (RingHom.congr_fun hAlg)
  subst hz hx
  intro t s e
  have hCoord := orderedCanonicalDualNormalizedChartIso_inv_refinement_eval K k D E f hf hDE ix hs
    U V hUV hV hSocle hle (a ⊗ₜ[R] l) x
  have hCoeff := orderedCanonicalDualChart_coinduced_eval_baseChange K k D E hSocle T u hu
    (FT) (GT) (hFT) hS hL (cT) a x l (z := a ⊗ₜ[R] l) rfl
  exact (hCoord.trans (nestedChartResidualCoefficientMap_toDual_of_eq K D E hn f (q₀) rfl
    (hFT) hL HEq.rfl)).trans hCoeff.symm

end QtSelection.Geometry.MonomialChart.Atlas
