import QtSelection.Geometry.MonomialChart.Atlas.AffineChartSectionEqualOpen
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedCanonicalResidualChartRefinement
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualNormalizedSubopenEvaluation

/-!
# The values of the inverse comparison in an affine refinement
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character Representable QuadraticChart

universe u

set_option quotPrecheck false
set_option maxHeartbeats 2400000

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
local notation "Q₁" => nestedHilbertFirstFamily K (k + 1) ((k + 1) + 1)
  ((q₀) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
local notation "Q₂" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1)
  ((q₀) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
local notation "h₀" => nestedHilbert_affinePoint_containment K (k + 1) (q₀)
local notation "W" => ModuleCat.of R (Dual R (AffineFamily.containmentKernel (Q₁) (Q₂) (h₀)))
local notation "H" => ModuleCat.of R (Dual R (⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (Q₂).ideal)))

set_option hygiene false
local notation "q" => Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (j)
local notation "hq" => nestedResidualRefinement_overBase K D E hn f
local notation "eω" => nestedCanonicalSheafChartIsoOfSections K D E hDE ix hs hn
local notation "C" => chartAffineOpenCanonicalActualEquiv K D E hDE ix hs hn f hf
local notation "Cω" => nestedCanonicalResidualAffineSectionCoordinates K T (q) (hq) (C)
set_option hygiene true

variable {T : Type u} [CommRing T] [Algebra K T]
  (f : CommRingAlgHom K (nestedChartRing K D E) T)
  [IsOpenImmersion (Spec.map (CommRingCat.ofHom f.toRingHom))]
  (hf : f.toRingHom.FormallyEtale)
  (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin (k + 1))) ≃ ULift.{u} (Fin ((k + 1) + 1)))
  (hs : ∀ i : ULift.{u} (Fin (k + 1)), ferrersWords E (ix (some i)) = ferrersWords D i)

variable (U : (Spec (CommRingCat.of (nestedChartRing K D E))).Opens)
  (V : (nestedHilbertScheme K (k + 1) ((k + 1) + 1)).Opens)
  (hUV : nestedChartToGlobal K D E (Nat.succ_pos k) (Nat.succ_pos (k + 1)) ''ᵁ U = V)
  (hV : (Spec.map (CommRingCat.ofHom f.toRingHom) ≫
    nestedChartToGlobal K D E (Nat.succ_pos k) (Nat.succ_pos (k + 1))).opensRange = V)

omit [IsAlgClosed K] [Flat (isospectralToHilbert K hn)] in
/-- The canonical chart generator, read in native coordinates on an affine
refinement of the image open, extends the corresponding residual functional. -/
theorem orderedCanonicalDualCanonicalGenerator_affine_refinement (η : W) :
    letI : Algebra R T := f.toRingHom.toAlgebra
    (Cω).hom ((ω).presheaf.map (eqToHom hV).op ((ω).presheaf.map (eqToHom hUV.symm).op
      ((eω).inv.app U (tilde.toOpen (W) U η)))) =
      (nestedChartResidualCoefficientMap_isBaseChange K D E hn f).toDual η := by
  let : Algebra R T := f.toRingHom.toAlgebra
  let hqU := hV.trans hUV.symm
  let x := (eω).inv.app U (tilde.toOpen (W) U η)
  have he := affineModuleSectionsIsoOfFactor_hom_via_eqToHom (j) (q) rfl U V hV hUV (ω) x
  refine (congrArg (Cω).hom he).trans ?_
  exact nestedCanonicalSheafChartIsoOfSections_restrict_toOpen K D E f hDE ix hs hn hf U hqU η

variable (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)

/-- The inverse comparison on ambient chart generators, read as a residual
functional on an actual affine refinement. -/
theorem orderedCanonicalDualNormalizedChartIso_inv_refinement_eval
    (hle : V ≤ (j).opensRange) (v : A ⊗[R] (H)) (x : A) :
    letI : Algebra R T := f.toRingHom.toAlgebra
    let t := orderedCanonicalDualNormalizedChartIso K k D E hDE ix hs hSocle
    let z := orderedCanonicalDualChartDeterminantGenerator K k D E U v
    let y := orderedCanonicalDualChartAlgebraGenerator K k D E U x
    let x₀ := (P).presheaf.map (eqToHom hUV.symm).op y
    let z₀ := (G).presheaf.map (eqToHom hUV.symm).op z
    let s := moduleMorphismOnOpen (j).opensRange (moduleIsoOnChartImage j t).inv hle z₀
    let e := schemeModuleInternalHomSectionEval (P) (ω) V ((F).app V s) x₀
    (Cω).hom ((ω).presheaf.map (eqToHom hV).op e) =
      (nestedChartResidualCoefficientMap_isBaseChange K D E hn f).toDual
        ((affineDualProjectionToCoinduced R A (W)
          (orderedNestedTensorChartDeterminantEquiv K k D E hSocle v)).eval x) := by
  intro t z y x₀ z₀ s e
  let η := ((affineDualProjectionToCoinduced R A (W)
    (orderedNestedTensorChartDeterminantEquiv K k D E hSocle v)).eval x)
  have h := orderedCanonicalDualNormalizedChartIso_inv_subopen_eval K k D E hDE ix hs hSocle
    U V hUV hle v x
  exact (congrArg (fun w : Γ(ω, V) ↦ (Cω).hom ((ω).presheaf.map (eqToHom hV).op w)) h).trans
    (orderedCanonicalDualCanonicalGenerator_affine_refinement K k D E f hf hDE ix hs U V hUV hV η)

end QtSelection.Geometry.MonomialChart.Atlas
