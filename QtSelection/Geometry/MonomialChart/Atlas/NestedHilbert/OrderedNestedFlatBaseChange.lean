import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedFlatDepth
import QtSelection.Geometry.SmoothOverField

/-!
# Flatness of the ordered nested projection and the raw fibre product
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


variable (K : Type u) [Field K] [Algebra ℚ K]

/-- The scheme-theoretic pullback before taking the ordered nested reduction. -/
abbrev orderedNestedFirstRaw (k : ℕ) : Scheme.{u} :=
  pullback (nestedHilbertFirstProjection K (k + 1) ((k + 1) + 1))
    (isospectralToHilbert K (Nat.succ_pos k))

/-- Flatness of the smaller isospectral projection passes to the actual
ordered nested scheme when the raw pullback is reduced. -/
theorem orderedNestedFirstToNested_flat_of_smaller_flat_of_raw_reduced (k : ℕ)
    [Flat (isospectralToHilbert K (Nat.succ_pos k))] [IsReduced (orderedNestedFirstRaw K k)] :
    Flat (orderedNestedFirstToNested K k) := by
  have : IsIso (schemeReductionι (orderedNestedFirstRaw K k)) :=
    isIso_of_isClosedImmersion_of_surjective _
  change Flat (schemeReductionι (orderedNestedFirstRaw K k) ≫ pullback.fst _ _)
  infer_instance

/-- When the smaller length is one, the raw pullback is already the
ordinary nested scheme: there is a unique ordering of a single point. -/
instance orderedNestedFirstToNested_lengthTwo_isIso :
    IsIso (orderedNestedFirstToNested K 0) := by
  let N := nestedHilbertScheme K 1 2
  let f := nestedHilbertFirstProjection K 1 2
  let g := isospectralToHilbert K (Nat.succ_pos 0)
  let p : orderedNestedFirstRaw K 0 ⟶ N := pullback.fst f g
  have : IsIso g := inferInstanceAs (IsIso (isospectralToHilbert K Nat.one_pos))
  have : IsIso p := by
    change IsIso (pullback.fst f g)
    infer_instance
  have : IsReduced N := isReduced_of_smooth_over_field (nestedHilbertToBase K 1 2)
  have : IsReduced (orderedNestedFirstRaw K 0) := isReduced_of_isOpenImmersion p
  have : IsIso (schemeReductionι (orderedNestedFirstRaw K 0)) :=
    isIso_of_isClosedImmersion_of_surjective _
  change IsIso (schemeReductionι (orderedNestedFirstRaw K 0) ≫ p)
  infer_instance

end QtSelection.Geometry.MonomialChart.Atlas
