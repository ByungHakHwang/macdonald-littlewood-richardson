import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.Global

/-!
# The empty first subscheme in the nested Hilbert incidence
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] (m : ℕ)

@[simp]
theorem nestedHilbertIdeal_zero_left : nestedHilbertIdeal S 0 m = ⊥ := by
  refine Scheme.IdealSheafData.ext (funext fun U => ?_)
  let F := nestedHilbertFirstFamily S 0 m U.2.fromSpec
  let G := nestedHilbertSecondFamily S 0 m U.2.fromSpec
  change F.containmentIdeal G = ⊥
  apply le_antisymm _ bot_le
  apply (AffineFamily.containmentIdeal_le_iff_containsModulo F G ⊥).mpr
  rw [AffineFamily.ideal_eq_top_of_length_zero]
  exact le_top

instance : IsIso (nestedHilbertInclusion S 0 m) :=
  (Scheme.isIso_subschemeι_iff_eq_bot (nestedHilbertIdeal S 0 m)).mpr
    (nestedHilbertIdeal_zero_left S m)

/-- A length-(m) family determines a unique nested pair whose first family is empty. -/
def nestedHilbertZeroLeftIso : nestedHilbertScheme S 0 m ≅ hilbertScheme S m := by
  letI : IsIso (hilbertToBase S 0) := inferInstanceAs
    (IsIso (𝟙 (Spec (CommRingCat.of S))))
  exact asIso (nestedHilbertInclusion S 0 m ≫
    pullback.snd (hilbertToBase S 0) (hilbertToBase S m))

@[simp]
theorem nestedHilbertZeroLeftIso_hom :
    (nestedHilbertZeroLeftIso S m).hom =
      nestedHilbertInclusion S 0 m ≫ pullback.snd (hilbertToBase S 0) (hilbertToBase S m) :=
  rfl

end QtSelection.Geometry.MonomialChart.Atlas
