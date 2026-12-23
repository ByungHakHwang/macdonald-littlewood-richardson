import QtSelection.Geometry.Canonical.StructurePushforwardEqualOpen
import QtSelection.Geometry.AffineFamily.FamilyDeterminantDualCoefficient
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualOverlapActualPairing
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualRefinementPureEvaluation
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedOverlapAlgebraGenerators

/-!
# Evaluation of the first normalized comparison on the common overlap
-/

noncomputable section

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
local notation "o" => (ω).val.obj (op (V))
local notation "g₀" => (G).val.obj (op (V))
local notation "a₀" => (P).val.obj (op (V))
local notation "hT" => nestedChartRefinement_smallFamily_of_universalBaseChange K D E hn (f)
local notation "eh" => orderedCanonicalDualOverlapTargetSectionIso K k D E D' E'
local notation "R" => nestedChartRing K D E
local notation "A₀" => nestedOrderedChartTensorRing K D E
local notation "U" => (j) ⁻¹ᵁ (V)
local notation "hIm" => ((j).image_preimage_eq_opensRange_inf (V)).trans
  (inf_eq_right.mpr (inf_le_left : (V) ≤ (j).opensRange))
local notation "q₀" => orderedNestedTensorChartBasePoint K k D E
local notation "Q₀" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1)
  ((q₀) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
local notation "γ" => nestedChartRefinement_largeFamily K D E hn (f)
local notation "g₁" => orderedNestedOverlapDeterminantGenerator_first K k D E D' E'
local notation "a₁" => orderedNestedOverlapAlgebraGenerator_first K k D E D' E'
local notation "hF" => (nestedChartOverlapCoeffHom_formallyEtale K D E D' E' hn hm).1
local notation "F" => schemeModuleDualTensorInternalHomMap (P) (ω)
local notation "σ" => orderedNestedOverlapSectionIso K k D E D' E'

attribute [local instance] nestedChartOverlapAlgebra orderedNestedOverlapFirstSmallerAlgebra

set_option hygiene false
local notation "d" => orderedCanonicalDualChartCoefficientEquiv K k D hSocle T (FT) (GT) (hT) (cT)
local notation "D₀" => ModuleCat.of R (Dual R (⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (Q₀).ideal)))
local notation "w" => orderedCanonicalDualOverlapCanonicalSectionIso K k D E D' E' hDE ix hs
local notation "e" => orderedCanonicalDualNormalizedChartIso K k D E hDE ix hs hSocle
set_option hygiene true

variable [Module.Finite (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Projective (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Finite (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D (nestedChartOverlapRing K D E D' E'))]
  [Module.Projective (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D (nestedChartOverlapRing K D E D' E'))]
  (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)

variable (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin (k + 1))) ≃ ULift.{u} (Fin ((k + 1) + 1)))
  (hs : ∀ t : ULift.{u} (Fin (k + 1)), ferrersWords E (ix (some t)) = ferrersWords D t)

attribute [local instance] orderedCanonicalDualOverlapFirstSpecOpen

/-- The first comparison agrees with a pairing whose actual section values
are given by coinduction in the first native overlap coordinates. -/
theorem orderedCanonicalDualOverlapActualPairing_first
    (B₀ : (g₀) →ₗ[RΓ] (a₀) →ₗ[RΓ] (o))
    (hRead : ∀ (z : Γ(G, V)) (y : Γ(P, V)),
      (w).hom.hom (B₀ z y) = ((d) ((eh).hom z)).eval ((σ).hom y))
    (a x : A₀) (l : D₀) :
    let z := (g₁) (a ⊗ₜ[R] l)
    let y := (a₁) x
    let s := moduleMorphismOnOpen (j).opensRange (moduleIsoOnChartImage j (e)).inv inf_le_left z
    schemeModuleInternalHomSectionEval (P) (ω) (V) ((F).app (V) s) y = B₀ z y := by
  intro z y s
  let η := orderedCanonicalDualOverlapFirstCanonical_opensRange K k D E D' E'
  let c := (w)
  have hChart := orderedCanonicalDualNormalizedChartIso_inv_refinement_eval_tmul K k D E (f) (hF)
    hDE ix hs (U) (V) (hIm) η hSocle rfl (orderedNestedOverlapFirstCoeffOverSmaller K k D E D' E')
    rfl (hT) (γ) inf_le_left a x l z y rfl rfl
  dsimp only at hChart
  have hA := orderedNestedOverlapAlgebraGenerator_first_eval K k D E D' E' x
  have hG := orderedCanonicalDualOverlapTarget_first_pure K k D E D' E' a l
  have hP := (hRead z y).trans (congrArg₂ (fun u v ↦ ((d) u).eval v) hG hA)
  apply c.toLinearEquiv.injective
  refine (orderedCanonicalDualOverlapCanonicalSectionIso_hom_native K k D E D' E' hDE ix hs _).trans ?_
  dsimp only [s]
  with_reducible_and_instances refine hChart.trans ?_
  exact hP.symm

end QtSelection.Geometry.MonomialChart.Atlas
