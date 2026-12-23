import QtSelection.Geometry.Canonical.AffineCoinducedSectionPairing
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualGlobalDeterminant
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedChartSmallerFamilyBaseChange
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualChartCoefficient
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualOverlapCanonicalCoordinates
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedOverlapSections

/-!
# Coinduction as a bilinear pairing on actual overlap sections
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily Canonical Character Representable QuadraticChart

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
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
local notation "τ" => nestedChartOverlapSectionIso K (n := k + 1) hn D D' E E'
local notation "Dₜ" => Dual T (⋀[T]^((k + 1) + 1) (MvPolynomial PlaneVar T ⧸ (GT).ideal))
local notation "H" => ModuleCat.of T ((A) ⊗[T] (Dₜ))
local notation "W" => ModuleCat.of T (Dual T (nestedChartResidualModuleAt K T (q)))
local notation "RS" => ModuleCat.restrictScalars (τ).hom.hom
local notation "o" => (ω).val.obj (op (V))
local notation "g₀" => (G).val.obj (op (V))
local notation "a₀" => (P).val.obj (op (V))
local notation "hT" => nestedChartRefinement_smallFamily_of_universalBaseChange K D E hn (f)

attribute [local instance] nestedChartOverlapAlgebra orderedNestedOverlapFirstSmallerAlgebra

set_option hygiene false
local notation "d" => orderedCanonicalDualChartCoefficientEquiv K k D hSocle T (FT) (GT) (hT) (cT)
local notation "w" => orderedCanonicalDualOverlapCanonicalSectionIso K k D E D' E' hDE ix hs
set_option hygiene true

variable [Module.Finite (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Projective (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Finite (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D (nestedChartOverlapRing K D E D' E'))]
  [Module.Projective (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D (nestedChartOverlapRing K D E D' E'))]
  (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)

variable (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin (k + 1))) ≃ ULift.{u} (Fin ((k + 1) + 1)))
  (hs : ∀ t : ULift.{u} (Fin (k + 1)), ferrersWords E (ix (some t)) = ferrersWords D t)

/-- Coinduction written as a bilinear pairing of the actual determinant and
ordered algebra sections in their first common affine coordinates. -/
def orderedCanonicalDualOverlapSectionPairing
    (g : (g₀) ≅ (RS).obj (H)) (a : (a₀) ≅ (RS).obj (ModuleCat.of T (A))) :
    (g₀) →ₗ[RΓ] (a₀) →ₗ[RΓ] (o) :=
  affineCoinducedSectionPairing (τ).hom.hom (A) (Dₜ) (W) (d) g a (w)

/-- In the first native coordinates, this actual pairing has the
coinduction value on the two native input coordinates. -/
theorem orderedCanonicalDualOverlapSectionPairing_native
    (g : (g₀) ≅ (RS).obj (H)) (a : (a₀) ≅ (RS).obj (ModuleCat.of T (A)))
    (z : Γ(G, V)) (x : Γ(P, V)) :
    (w).hom (orderedCanonicalDualOverlapSectionPairing K k D E D' E' hSocle hDE ix hs g a z x) =
      ((d) (g.hom z)).eval (a.hom x) := by
  delta orderedCanonicalDualOverlapSectionPairing affineCoinducedSectionPairing
  exact (w).inv_hom_id_apply _

end QtSelection.Geometry.MonomialChart.Atlas
