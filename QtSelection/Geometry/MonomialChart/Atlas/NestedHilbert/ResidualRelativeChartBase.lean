import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualRelativeAffineChart

/-!
# The relative ordered chart comparison over its affine base
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)
open AffineFamily

universe u


variable (S R : Type u) [CommRing S] [CommRing R] [Algebra S R] [Algebra ℚ S]
variable (n : ℕ)

local notation "ρ" => isospectralToResidualAmbient S n
local notation "α" => nestedHilbertToPlaneResidualAmbient S n

variable (x : Spec (CommRingCat.of R) ⟶ isospectralHilbertScheme S (Nat.succ_pos n))

omit [Algebra S R] in
private theorem orderedNestedResidualFiberComparison_fst :
    orderedNestedResidualFiberComparison S n x ≫ pullback.fst (x ≫ ρ) α =
      pullback.fst x (orderedNestedResidualProjection S n) := by
  unfold orderedNestedResidualFiberComparison orderedNestedResidualRawFiberIso
  simp only [Category.assoc, pullbackRightPullbackFstIso_hom_fst,
    pullbackLeftPullbackSndIso_inv_fst]

variable (k : ℕ)
variable (y : Spec (CommRingCat.of R) ⟶ isospectralHilbertScheme S (Nat.succ_pos (k + 1)))
variable (H : AffineFamily PlaneVar R (k + 2)) (d : PlaneVar → R)
variable (hy : y ≫ isospectralToResidualAmbient S (k + 1) =
  fixedNestedResidualTarget H d ≫ nestedResidualAmbientCoefficientMap S R (k + 1) ≫
    (nestedHilbertResidualAmbientIsoPlane S (k + 1)).hom)

/-- The ordinary comparison is a morphism over the original affine base. -/
@[reassoc (attr := simp)]
theorem orderedRelativeResidualComparison_comp_toBase :
    orderedRelativeResidualComparison S k y H d hy ≫ fixedNestedResidualFiberToBase H d =
      pullback.fst y (orderedNestedFirstToLarge S k) := by
  unfold orderedRelativeResidualComparison
  simp only [Category.assoc, orderedNestedOrdinaryFixedCoefficientFiberIso_hom_comp_toBase,
    orderedNestedResidualFiberComparison_fst]
  unfold orderedNestedFirstFiberIsoResidual
  simp [pullback.map]

end QtSelection.Geometry.MonomialChart.Atlas
