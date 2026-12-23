import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualOverlapNativeCanonicalKernel
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualOverlapCanonicalTransition
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualOverlapSecondRead

/-!
# Evaluation of the second normalized comparison on the common overlap
-/

noncomputable section

-- The unused section variable check searches each proof term without a
-- cache. It is a large part of the elaboration time of this module.
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Module Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily Canonical Character Representable QuadraticChart

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option maxRecDepth 3500

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "Z" => orderedNestedFirstScheme K k
local notation "T" => nestedChartOverlapRing K D E D' E'
local notation "A" => orderedChartFiberRing K D T
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "j'" => nestedChartToGlobal K D' E' hn hm
local notation "V" => (j).opensRange ⊓ (j').opensRange
local notation "p" => orderedNestedFirstToNested K k
local notation "P" => (Scheme.Modules.pushforward p).obj (SheafOfModules.unit (Z).ringCatSheaf)
local notation "ω" => nestedHilbertCanonicalSheaf K (k + 1)
local notation "G" => orderedNestedLargerDeterminantDirectImage K k
local notation "f" => nestedChartOverlapFirstCoeffHom K D E D' E'
local notation "q" => Spec.map (CommRingCat.ofHom (f).toRingHom) ≫ (j)
local notation "qA" => (q) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1)
local notation "FT" => nestedHilbertFirstFamily K (k + 1) ((k + 1) + 1) (qA)
local notation "GT" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) (qA)
local notation "cT" => nestedHilbert_affinePoint_containment K (k + 1) (q)
local notation "RΓ" => Γ(N, V)
local notation "H" => A ⊗[T] Dual T (⋀[T]^((k + 1) + 1) (MvPolynomial PlaneVar T ⧸ (GT).ideal))
local notation "o" => (ω).val.obj (op (V))
local notation "g₀" => (G).val.obj (op (V))
local notation "a₀" => (P).val.obj (op (V))
local notation "hT" => nestedChartRefinement_smallFamily_of_universalBaseChange K D E hn (f)
local notation "R₂" => nestedChartRing K D' E'
local notation "A₂" => nestedOrderedChartTensorRing K D' E'
local notation "f₂" => nestedChartOverlapSecondCoeffHom K D E D' E' hn hm
local notation "q₀₂" => orderedNestedTensorChartBasePoint K k D' E'
local notation "q₂" => Spec.map (CommRingCat.ofHom (f₂).toRingHom) ≫ (j')
local notation "ι" => nestedHilbertInclusion K (k + 1) ((k + 1) + 1)
local notation "G₂" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) ((q₂) ≫ (ι))
local notation "Q₂" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) ((q₀₂) ≫ (ι))
local notation "hQ" => @id ((q) = (q₂))
  (nestedChartOverlapClassifying_eq K (n := k + 1) hn D D' E E')
local notation "hG" => congrArg (fun t : Spec (CommRingCat.of T) ⟶ (N) ↦
  nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) (t ≫ (ι))) (hQ)
local notation "γ₂" => nestedChartRefinement_largeFamily K D' E' hn (f₂)
local notation "g₂" => orderedNestedOverlapDeterminantGenerator_second K k D E D' E'
local notation "a₂" => orderedNestedOverlapAlgebraGenerator_second K k D E D' E'
local notation "f₀₂" => orderedChartFiberCoefficientHom K D' R₂ T
  (orderedNestedOverlapSecondCoeffOverSmaller K k D E D' E')
local notation "hS" => orderedNestedOverlapSmaller_classifying_eq K k D D' E E'
local notation "β" => orderedChartFiberOverlapEquiv K D D' hn T (hS)
local notation "hForm" => (nestedChartOverlapCoeffHom_formallyEtale K D E D' E' hn hm).2
local notation "F" => schemeModuleDualTensorInternalHomMap (P) (ω)
local notation "eh" => orderedCanonicalDualOverlapTargetSectionIso K k D E D' E'
local notation "σ" => orderedNestedOverlapSectionIso K k D E D' E'
local notation "η" => orderedCanonicalDualOverlapSecond_opensRange K k D E D' E'
local notation "qBase₂" => nestedResidualRefinement_overBase K D' E' hn (f₂)
local notation "ℓ₂[" l "]" =>
  (familyDeterminantCoefficientMapOfEq_isBaseChange (Q₂) (G₂) (γ₂)).toDual (l)
local notation "coeff₂[" a "," l "]" => (β) ((f₀₂) (a)) ⊗ₜ[T]
  familyDeterminantDualCongr (G₂) (GT) (hG).symm (ℓ₂[l])

attribute [local instance] nestedChartOverlapAlgebra orderedNestedOverlapFirstSmallerAlgebra
  orderedNestedOverlapSecondSmallerAlgebra orderedLargerDeterminantOverlapSecondBaseAlgebra

set_option hygiene false
local notation "d" => orderedCanonicalDualChartCoefficientEquiv K k D hSocle T (FT) (GT) (hT) (cT)
local notation "D₂" => ModuleCat.of R₂ (Dual R₂ (⋀[R₂]^((k + 1) + 1) (MvPolynomial PlaneVar R₂ ⧸ (Q₂).ideal)))
local notation "w" => orderedCanonicalDualOverlapCanonicalSectionIso K k D E D' E' hDE ix hs
local notation "e₂" => orderedCanonicalDualNormalizedChartIso K k D' E' hDE' ix' hs' hSocle
local notation "C₂" => chartAffineOpenCanonicalActualEquiv K D' E' hDE' ix' hs' hn (f₂) (hForm)
local notation "read₂" => orderedCanonicalDualOverlapSecondRead K k D E D' E' hSocle hDE' ix' hs'
set_option hygiene true

variable [Module.Finite (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Projective (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Finite (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D (nestedChartOverlapRing K D E D' E'))]
  [Module.Projective (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D (nestedChartOverlapRing K D E D' E'))]
  (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)

variable (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin (k + 1))) ≃ ULift.{u} (Fin ((k + 1) + 1)))
  (hs : ∀ t : ULift.{u} (Fin (k + 1)), ferrersWords E (ix (some t)) = ferrersWords D t)

variable [Module.Finite (CoordinateRing K (ferrersWords D')) (reducedOrderedChartRing K D')]
  [Module.Projective (CoordinateRing K (ferrersWords D')) (reducedOrderedChartRing K D')]
  [Module.Finite (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D' (nestedChartOverlapRing K D E D' E'))]
  [Module.Projective (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D' (nestedChartOverlapRing K D E D' E'))]
  (hDE' : D'.down.val.cells ⊆ E'.down.val.cells)
  (ix' : Option (ULift.{u} (Fin (k + 1))) ≃ ULift.{u} (Fin ((k + 1) + 1)))
  (hs' : ∀ t : ULift.{u} (Fin (k + 1)), ferrersWords E' (ix' (some t)) = ferrersWords D' t)

attribute [local instance] orderedCanonicalDualOverlapSecondSpecOpen

private theorem orderedCanonicalDualOverlapSecondRead_inFirstCoordinates (a x : A₂) (l : D₂) :
    (w).hom.hom ((read₂) a x l) = ((d) (coeff₂[a,l])).eval ((β) ((f₀₂) x)) := by
  refine orderedCanonicalDualOverlapNativeCanonicalSection_eq K k D E D' E' hSocle
    (qBase₂) (C₂) (V) (η) ((read₂) a x l) _ ((f₀₂) a) ((f₀₂) x) (ℓ₂[l]) ?_ ?_
  · intro v
    delta orderedCanonicalDualOverlapCanonicalSectionIso nestedChartOverlapSectionIso
    have h := orderedCanonicalDualOverlapCanonicalSectionIso_hom_second K k D E D' E'
      hDE ix hs hDE' ix' hs' ((read₂) a x l) v
    with_reducible_and_instances exact h
  · have h := orderedCanonicalDualOverlapSecondRead_coordinates K k D E D' E' hSocle
      hDE' ix' hs' a x l
    with_reducible_and_instances exact h

/-- The second comparison yields the same overlap pairing on its native
pure determinant and ordered algebra generators. -/
theorem orderedCanonicalDualOverlapActualPairing_second
    (B₀ : (g₀) →ₗ[RΓ] (a₀) →ₗ[RΓ] (o))
    (hRead : ∀ (z : Γ(G, V)) (y : Γ(P, V)),
      (w).hom.hom (B₀ z y) = ((d) ((eh).hom z)).eval ((σ).hom y))
    (hTarget : ∀ (a : A₂) (l : D₂), (eh).hom ((g₂) (a ⊗ₜ[R₂] l)) =
      (β) ((f₀₂) a) ⊗ₜ[T] familyDeterminantDualCongr (G₂) (GT) (hG).symm
        ((familyDeterminantCoefficientMapOfEq_isBaseChange (Q₂) (G₂) (γ₂)).toDual l))
    (a x : A₂) (l : D₂) :
    let z := (g₂) (a ⊗ₜ[R₂] l)
    let y := (a₂) x
    let s := moduleMorphismOnOpen (j').opensRange (moduleIsoOnChartImage j' (e₂)).inv inf_le_right z
    schemeModuleInternalHomSectionEval (P) (ω) (V) ((F).app (V) s) y = B₀ z y := by
  intro z y s
  let c := (w)
  have hA := orderedNestedOverlapAlgebraGenerator_second_eval K k D E D' E' x
  have hG' := hTarget a l
  have hPairing := (hRead z y).trans
    (congrArg₂ (fun (t : H) (b : A) ↦ ((d) t).eval b) hG' hA)
  have hValue := orderedCanonicalDualOverlapSecondRead_inFirstCoordinates K k D E D' E' hSocle
    hDE ix hs hDE' ix' hs' a x l
  change (read₂) a x l = B₀ z y
  exact c.toLinearEquiv.injective (hValue.trans hPairing.symm)

end QtSelection.Geometry.MonomialChart.Atlas
