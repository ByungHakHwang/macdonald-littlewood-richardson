import QtSelection.Geometry.MonomialChart.Atlas.AffineStructurePushforwardSectionCoordinates
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedOverlapStructure
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualOverlapPairing
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualOverlapTargetCoordinates

/-!
# The actual coinduction pairing on the common overlap
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily Canonical Character Representable QuadraticChart

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "Z" => orderedNestedFirstScheme K k
local notation "T" => nestedChartOverlapRing K D E D' E'
local notation "B" => CoordinateRing K (ferrersWords D)
local notation "C" => reducedOrderedChartRing K D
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
local notation "τ" => nestedChartOverlapSectionIso K (n := k + 1) hn D D' E E'
local notation "RS" => ModuleCat.restrictScalars (τ).hom.hom
local notation "o" => (ω).val.obj (op (V))
local notation "g₀" => (G).val.obj (op (V))
local notation "a₀" => (P).val.obj (op (V))
local notation "hT" => nestedChartRefinement_smallFamily_of_universalBaseChange K D E hn (f)
local notation "eh" => orderedCanonicalDualOverlapTargetSectionIso K k D E D' E'
local notation "σ" => orderedNestedOverlapSectionIso K k D E D' E'
local notation "qOpen" => Spec.algebraMap (nestedChartRing K D E) T ≫ (j)
local notation "dOpen" => orderedNestedOverlapInclusion K k D E D' E'
local notation "hVOpen" => nestedChartOverlap_opensRange K D E D' E' hn hm
local notation "hYOpen" => orderedNestedOverlapInclusion_opensRange K k D E D' E'

attribute [local instance] nestedChartOverlapAlgebra orderedNestedOverlapFirstSmallerAlgebra

-- These notations name later binders. Without hygiene, these names resolve at each use,
-- and the notation commands do not elaborate the finite projective binders.
set_option hygiene false
local notation "d" => orderedCanonicalDualChartCoefficientEquiv K k D hSocle T (FT) (GT) (hT) (cT)
local notation "L" => (RS).obj (ModuleCat.of T (A))
local notation "w" => orderedCanonicalDualOverlapCanonicalSectionIso K k D E D' E' hDE ix hs
local notation "hSquare" => (orderedNestedOverlapInclusion_isPullback K k D E D' E').w.symm
local notation "R" => nestedChartRing K D E
local notation "A₀" => nestedOrderedChartTensorRing K D E
local notation "q₀" => orderedNestedTensorChartBasePoint K k D E
local notation "Q₀" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1)
  ((q₀) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
local notation "D₀" => ModuleCat.of R (Dual R (⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (Q₀).ideal)))
local notation "Dₜ" => ModuleCat.of T (Dual T (⋀[T]^((k + 1) + 1) (MvPolynomial PlaneVar T ⧸ (GT).ideal)))
local notation "γ" => nestedChartRefinement_largeFamily K D E hn (f)
local notation "g₁" => orderedNestedOverlapDeterminantGenerator_first K k D E D' E'
local notation "f₀" => orderedChartFiberCoefficientHom K D R T
  (orderedNestedOverlapFirstCoeffOverSmaller K k D E D' E')
set_option hygiene true

variable [Module.Finite (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Projective (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Finite (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D (nestedChartOverlapRing K D E D' E'))]
  [Module.Projective (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D (nestedChartOverlapRing K D E D' E'))]
  (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)

variable (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin (k + 1))) ≃ ULift.{u} (Fin ((k + 1) + 1)))
  (hs : ∀ t : ULift.{u} (Fin (k + 1)), ferrersWords E (ix (some t)) = ferrersWords D t)

attribute [local instance] orderedLargerDeterminantOverlapFirstBaseOpen

/-- The ordered algebra coordinates with the module scalars used by the
native coinduction pairing. -/
def orderedCanonicalDualOverlapPairingAlgebraSectionIso : (a₀) ≅ L :=
  affineStructurePushforwardSectionCoordinateIso («X» := N) («Y» := Z) (p) (qOpen) (dOpen)
    (hSquare) (V) (hVOpen) (hYOpen)

omit [Module.Finite B C] [Module.Projective B C] [Module.Finite T A] [Module.Projective T A] in
/-- Reading the ordered coefficient of a section uses its ring coordinates. -/
theorem orderedCanonicalDualOverlapPairingAlgebraSectionIso_hom_apply (x : Γ(P, V)) :
    (orderedCanonicalDualOverlapPairingAlgebraSectionIso K k D E D' E').hom x = (σ).hom x :=
  affineStructurePushforwardSectionCoordinateIso_hom_apply («X» := N) («Y» := Z) (p) (qOpen) (dOpen)
    (hSquare) (V) (hVOpen) (hYOpen) x

local notation "ea" => orderedCanonicalDualOverlapPairingAlgebraSectionIso K k D E D' E'

/-- The canonical coinduction pairing on the actual common open, using
its native determinant, ordered structure and residual coordinates. -/
def orderedCanonicalDualOverlapActualPairing : (g₀) →ₗ[RΓ] (a₀) →ₗ[RΓ] (o) :=
  orderedCanonicalDualOverlapSectionPairing K k D E D' E' hSocle hDE ix hs (eh) (ea)

/-- In common affine coordinates, the actual pairing is the native
coinduction evaluation. -/
theorem orderedCanonicalDualOverlapActualPairing_native (z : Γ(G, V)) (x : Γ(P, V)) :
    (w).hom.hom (orderedCanonicalDualOverlapActualPairing K k D E D' E' hSocle hDE ix hs z x) =
      ((d) ((eh).hom z)).eval ((σ).hom x) := by
  delta orderedCanonicalDualOverlapActualPairing
  have h := orderedCanonicalDualOverlapSectionPairing_native K k D E D' E' hSocle hDE ix hs
    (eh) (ea) z x
  with_reducible_and_instances refine h.trans ?_
  exact congrArg (((d) ((eh).hom z)).eval)
    (orderedCanonicalDualOverlapPairingAlgebraSectionIso_hom_apply K k D E D' E' x)

omit [Module.Finite B C] [Module.Projective B C] [Module.Finite T A] [Module.Projective T A] in
/-- The common determinant coordinates of a first-chart pure generator. -/
theorem orderedCanonicalDualOverlapTarget_first_pure (a : A₀) (l : D₀) :
    (eh).hom ((g₁) (a ⊗ₜ[R] l)) =
      (f₀) a ⊗ₜ[T] (familyDeterminantCoefficientMapOfEq_isBaseChange (Q₀) (GT) (γ)).toDual l := by
  let t := familyDeterminantDualCoefficientEquiv (Q₀) (GT) (γ)
  have hv := orderedNestedOverlapFirstDeterminantSectionIso_hom_generator_tmul K k D E D' E' (Dₜ) t a l
  have hd := familyDeterminantDualCoefficientEquiv_one_tmul (Q₀) (GT) (γ) l
  exact (orderedCanonicalDualOverlapTargetSectionIso_hom_native K k D E D' E' _).trans
    (hv.trans (congrArg (fun v : Dₜ ↦ (f₀) a ⊗ₜ[T] v) hd))

end QtSelection.Geometry.MonomialChart.Atlas
