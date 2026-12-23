import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedSplit
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.SeparatedForward

/-!
# Relative separatedness of the isospectral spaces

Both opens in the isospectral disjoint-union construction are separated over
the coefficient base. The forward union is a morphism over that base.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n m : ℕ}

instance isospectralToBase_isSeparated (hn : 0 < n) : IsSeparated (isospectralToBase S hn) := by
  unfold isospectralToBase
  infer_instance

variable (hn : 0 < n) (hm : 0 < m)

/-- The base map of a pair of isospectral points. -/
abbrev isospectralPairToBase : isospectralPair S hn hm ⟶ Spec (CommRingCat.of S) :=
  pullback.fst (isospectralToBase S hn) (isospectralToBase S hm) ≫ isospectralToBase S hn

instance isospectralPairToBase_isSeparated : IsSeparated (isospectralPairToBase S hn hm) := by
  unfold isospectralPairToBase
  infer_instance

/-- The base map of the disjoint input open. -/
abbrev isospectralPairDisjointOpenToBase :
    (isospectralPairDisjointOpen S hn hm : Scheme) ⟶ Spec (CommRingCat.of S) :=
  (isospectralPairDisjointOpen S hn hm).ι ≫ isospectralPairToBase S hn hm

instance isospectralPairDisjointOpenToBase_isSeparated :
    IsSeparated (isospectralPairDisjointOpenToBase S hn hm) := by
  unfold isospectralPairDisjointOpenToBase
  infer_instance

/-- The base map of the isospectral output open with separated labels. -/
abbrev isospectralBlocksSeparatedOpenToBase (h : 0 < n + m) :
    (isospectralBlocksSeparatedOpen S h : Scheme) ⟶ Spec (CommRingCat.of S) :=
  (isospectralBlocksSeparatedOpen S h).ι ≫ isospectralToBase S h

instance isospectralBlocksSeparatedOpenToBase_isSeparated (h : 0 < n + m) :
    IsSeparated (isospectralBlocksSeparatedOpenToBase S h) := by
  unfold isospectralBlocksSeparatedOpenToBase
  infer_instance

@[reassoc (attr := simp)]
theorem isospectralPairUnionOrderedMap_comp_toBase :
    isospectralPairUnionOrderedMap S hn hm ≫ orderedPointToBase S (n + m) =
      isospectralPairDisjointOpenToBase S hn hm := by
  let U := isospectralPairDisjointOpen S hn hm
  calc
    _ = U.ι ≫ (isospectralPairToOrderedPoints S hn hm ≫ pullback.fst _ _) ≫
        orderedPointToBase S n := by
      rw [isospectralPairUnionOrderedMap, ← orderedFirstBlockMap_comp_toBase S n m]
      simp only [U, Category.assoc, orderedAppendMap_comp_orderedFirstBlockMap_assoc]
    _ = U.ι ≫ pullback.fst _ _ ≫ (isospectralToOrderedPoints S hn ≫ orderedPointToBase S n) := by
      rw [isospectralPairToOrderedPoints_fst]
      simp only [Category.assoc]
    _ = _ := by rw [isospectralToOrderedPoints_comp_toBase]

@[reassoc (attr := simp)]
theorem isospectralPairUnionToSeparatedOpen_comp_toBase {T : Scheme.{u}} [IsReduced T]
    (a : T ⟶ (isospectralPairDisjointOpen S hn hm : Scheme)) (h : 0 < n + m) :
    isospectralPairUnionToSeparatedOpen S hn hm a h ≫ isospectralBlocksSeparatedOpenToBase S h =
      a ≫ isospectralPairDisjointOpenToBase S hn hm := by
  unfold isospectralBlocksSeparatedOpenToBase
  rw [← Category.assoc, isospectralPairUnionToSeparatedOpen_comp_ι,
    ← isospectralToOrderedPoints_comp_toBase S h, ← Category.assoc,
    isospectralPairUnion_toOrderedPoints, Category.assoc, isospectralPairUnionOrderedMap_comp_toBase]

end QtSelection.Geometry.MonomialChart.Atlas
