import QtSelection.Geometry.Canonical.StructurePushforwardEqualOpen
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualOverlapActualPairing
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualRefinementPureEvaluation
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedOverlapAlgebraGenerators
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedLargerDeterminantOverlapSecond

/-!
# The second normalized comparison in its affine coordinates
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily Canonical Character Representable QuadraticChart

universe u

set_option quotPrecheck false
set_option maxHeartbeats 5600000
set_option maxRecDepth 3500

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "Z" => orderedNestedFirstScheme K k
local notation "T" => nestedChartOverlapRing K D E D' E'
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "j'" => nestedChartToGlobal K D' E' hn hm
local notation "V" => (j).opensRange ⊓ (j').opensRange
local notation "p" => orderedNestedFirstToNested K k
local notation "P" => (Scheme.Modules.pushforward p).obj (SheafOfModules.unit (Z).ringCatSheaf)
local notation "ω" => nestedHilbertCanonicalSheaf K (k + 1)
local notation "R₂" => nestedChartRing K D' E'
local notation "A₂" => nestedOrderedChartTensorRing K D' E'
local notation "f₂" => nestedChartOverlapSecondCoeffHom K D E D' E' hn hm
local notation "U₂" => (j') ⁻¹ᵁ (V)
local notation "hIm" => ((j').image_preimage_eq_opensRange_inf (V)).trans
  (inf_eq_right.mpr (inf_le_right : (V) ≤ (j').opensRange))
local notation "q₀₂" => orderedNestedTensorChartBasePoint K k D' E'
local notation "q₂" => Spec.map (CommRingCat.ofHom (f₂).toRingHom) ≫ (j')
local notation "ι" => nestedHilbertInclusion K (k + 1) ((k + 1) + 1)
local notation "F₂" => nestedHilbertFirstFamily K (k + 1) ((k + 1) + 1) ((q₂) ≫ (ι))
local notation "G₂" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) ((q₂) ≫ (ι))
local notation "Q₂" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) ((q₀₂) ≫ (ι))
local notation "c₂" => nestedHilbert_affinePoint_containment K (k + 1) (q₂)
local notation "hT₂" => nestedChartRefinement_smallFamily_of_universalBaseChange K D' E' hn (f₂)
local notation "γ₂" => nestedChartRefinement_largeFamily K D' E' hn (f₂)
local notation "g₂" => orderedNestedOverlapDeterminantGenerator_second K k D E D' E'
local notation "a₂" => orderedNestedOverlapAlgebraGenerator_second K k D E D' E'
local notation "f₀₂" => orderedChartFiberCoefficientHom K D' R₂ T
  (orderedNestedOverlapSecondCoeffOverSmaller K k D E D' E')
local notation "hForm" => (nestedChartOverlapCoeffHom_formallyEtale K D E D' E' hn hm).2
local notation "F" => schemeModuleDualTensorInternalHomMap (P) (ω)
local notation "η" => orderedCanonicalDualOverlapSecond_opensRange K k D E D' E'
local notation "qBase₂" => nestedResidualRefinement_overBase K D' E' hn (f₂)

attribute [local instance] nestedChartOverlapAlgebra orderedNestedOverlapFirstSmallerAlgebra
  orderedNestedOverlapSecondSmallerAlgebra orderedLargerDeterminantOverlapSecondBaseAlgebra

-- These notations name later binders. Without hygiene, these names resolve at each use,
-- and the notation commands do not elaborate the finite projective binders.
set_option hygiene false
local notation "D₂" => ModuleCat.of R₂ (Dual R₂ (⋀[R₂]^((k + 1) + 1) (MvPolynomial PlaneVar R₂ ⧸ (Q₂).ideal)))
local notation "d₂" => orderedCanonicalDualChartCoefficientEquiv K k D' hSocle T (F₂) (G₂) (hT₂) (c₂)
local notation "e₂" => orderedCanonicalDualNormalizedChartIso K k D' E' hDE' ix' hs' hSocle
local notation "C₂" => chartAffineOpenCanonicalActualEquiv K D' E' hDE' ix' hs' hn (f₂) (hForm)
local notation "w₂" => nestedCanonicalResidualAffineSectionCoordinates K T (q₂) (qBase₂) (C₂)
set_option hygiene true

variable [hBC : Module.Finite (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [hBC' : Module.Projective (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [hTA : Module.Finite (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D (nestedChartOverlapRing K D E D' E'))]
  [hTA' : Module.Projective (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D (nestedChartOverlapRing K D E D' E'))]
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

/-- The second inverse chart evaluated on its native determinant and algebra generators. -/
def orderedCanonicalDualOverlapSecondRead (a x : A₂) (l : D₂) : Γ(ω, V) :=
  let z := (g₂) (a ⊗ₜ[R₂] l)
  let y := (a₂) x
  let s := moduleMorphismOnOpen (j').opensRange (moduleIsoOnChartImage j' (e₂)).inv inf_le_right z
  schemeModuleInternalHomSectionEval (P) (ω) (V) ((F).app (V) s) y

local notation "read₂" => orderedCanonicalDualOverlapSecondRead K k D E D' E' hSocle hDE' ix' hs'

omit hBC hBC' hTA hTA' in
/-- The read of the second inverse in the second native overlap coordinates. -/
theorem orderedCanonicalDualOverlapSecondRead_coordinates (a x : A₂) (l : D₂) :
    (w₂).hom ((ω).presheaf.map (eqToHom (η)).op ((read₂) a x l)) =
      ((d₂) ((f₀₂) a ⊗ₜ[T] (familyDeterminantCoefficientMapOfEq_isBaseChange (Q₂) (G₂) (γ₂)).toDual l)).eval ((f₀₂) x) := by
  have hChart := orderedCanonicalDualNormalizedChartIso_inv_refinement_eval_tmul K k D' E' (f₂) (hForm)
    hDE' ix' hs' (U₂) (V) (hIm) η hSocle rfl
    (orderedNestedOverlapSecondCoeffOverSmaller K k D E D' E') rfl (hT₂) (γ₂) inf_le_right a x l
    ((g₂) (a ⊗ₜ[R₂] l)) ((a₂) x) rfl rfl
  dsimp only at hChart
  dsimp only [orderedCanonicalDualOverlapSecondRead]
  set_option backward.isDefEq.respectTransparency false in
  with_reducible_and_instances exact hChart

end QtSelection.Geometry.MonomialChart.Atlas
