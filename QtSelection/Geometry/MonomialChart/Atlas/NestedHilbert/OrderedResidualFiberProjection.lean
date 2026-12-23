import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedFixedResidualScheme

/-!
# The ordered residual fibre comparison over its field
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

set_option maxHeartbeats 2400000

variable (S : Type u) [CommRing S] [Algebra ℚ S]
  {K : Type u} [Field K] [Algebra S K] (k : ℕ)

local notation "X" => isospectralHilbertScheme S (Nat.succ_pos (k + 1))
local notation "ρ" => isospectralToResidualAmbient S (k + 1)
local notation "γ" => nestedResidualAmbientCoefficientMap S K (k + 1)
local notation "e" => nestedHilbertResidualAmbientIsoPlane S (k + 1)

/-- The actual ordered fibre and the fixed residual socle fibre agree as
schemes over the field of the chosen point. -/
theorem orderedNestedFirstFiberIso_fixedResidual_hom_comp_toBase
    (x : Spec (CommRingCat.of K) ⟶ X) (G : AffineFamily PlaneVar K (k + 2)) (c : PlaneVar → K)
    (h : x ≫ ρ = fixedNestedResidualTarget G c ≫ γ ≫ (e).hom) :
    (orderedNestedFirstFiberIso_fixedResidual S k x G c h).hom ≫ fixedNestedResidualFiberToBase G c =
      pullback.fst x (orderedNestedFirstToLarge S k) := by
  simp only [orderedNestedFirstFiberIso_fixedResidual, Iso.trans_hom, Category.assoc,
    orderedNestedOrdinaryFixedCoefficientFiberIso_hom_comp_toBase]
  simp [orderedNestedResidualFiberIso, orderedNestedResidualFiberComparison,
    orderedNestedResidualRawFiberIso, orderedNestedFirstFiberIsoResidual]

end QtSelection.Geometry.MonomialChart.Atlas
