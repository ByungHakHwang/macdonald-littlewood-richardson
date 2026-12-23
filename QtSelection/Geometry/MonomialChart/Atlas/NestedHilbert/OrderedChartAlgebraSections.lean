import QtSelection.Geometry.MonomialChart.Atlas.AffineStructurePushforwardChartGenerators
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedChartCanonicalPushforward

/-!
# Actual regular sections of the ordered chart algebra
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character

universe u

set_option quotPrecheck false
set_option maxHeartbeats 1700000

set_option hygiene false
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "X" => Spec (CommRingCat.of R)
local notation "Z" => orderedNestedFirstScheme K k
local notation "j" => nestedChartToGlobal K D E (Nat.succ_pos k) (Nat.succ_pos (k + 1))
local notation "c" => orderedNestedTensorChartInclusion K k D E
local notation "p" => orderedNestedFirstToNested K k
local notation "P" => (Scheme.Modules.pushforward p).obj (SheafOfModules.unit (Z).ringCatSheaf)
local notation "a" => orderedNestedTensorChartPushforwardUnitIso K k D E
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- The native coefficient generator is a section of the actual ordered
structure direct image on the chart. -/
def orderedCanonicalDualChartAlgebraGenerator (U : (X).Opens) (x : A) :
    Γ((P).restrict j, U) :=
  (a).inv.app U ((affinePushforwardUnitIsoTilde R A).inv.app U (tilde.toOpen (ModuleCat.of R A) U x))

/-- Reading an actual chart coefficient section in an affine refinement
applies the ring homomorphism of that refinement. -/
theorem orderedCanonicalDualChartAlgebraGenerator_affine_refinement
    (U : (X).Opens) (x : A) {C : Type u} [CommRing C]
    (d : Spec (CommRingCat.of C) ⟶ Z) [IsOpenImmersion d]
    (v : CommRingCat.of A ⟶ CommRingCat.of C) (hd : d = Spec.map v ≫ c)
    (hU : d.opensRange = p ⁻¹ᵁ (j ''ᵁ U)) :
    (affineSpecOpenCoordinateIso d).hom ((Z).presheaf.map (eqToHom hU).op
      (orderedCanonicalDualChartAlgebraGenerator K k D E U x)) = v x := by
  have hr : (c).opensRange = (p) ⁻¹ᵁ (j).opensRange := by
    simpa only [TopologicalSpace.Opens.map_top, Scheme.Hom.image_top_eq_opensRange] using
      IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
        (orderedNestedTensorChart_isPullback K k D E) (⊤ : (X).Opens)
  exact affineStructurePushforwardChartIso_inv_toOpen_affine_refinement (p) (j) (c)
    (orderedNestedTensorChartInclusion_comp_forget K k D E) hr U x d v hd hU

end QtSelection.Geometry.MonomialChart.Atlas
