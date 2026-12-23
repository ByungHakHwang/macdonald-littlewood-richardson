import QtSelection.Geometry.MonomialChart.Atlas.HilbertProperties

/-!
# The union graph when one input is empty
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

variable (S : Type u) [CommRing S] (n : ℕ)

/-- Taking a product with the length-zero Hilbert scheme preserves the other factor. -/
def emptyLeftInputIso :
    pullback (hilbertToBase S 0) (hilbertToBase S n) ≅ hilbertScheme S n := by
  let : IsIso (pullback.snd (hilbertToBase S 0) (hilbertToBase S n)) :=
    (IsPullback.of_hasPullback _ _).isIso_snd_of_isIso
  exact asIso (pullback.snd (hilbertToBase S 0) (hilbertToBase S n))

/-- In the opposite input order the same identification is the first projection. -/
def emptyRightInputIso :
    pullback (hilbertToBase S n) (hilbertToBase S 0) ≅ hilbertScheme S n := by
  let : IsIso (pullback.fst (hilbertToBase S n) (hilbertToBase S 0)) :=
    (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso
  exact asIso (pullback.fst (hilbertToBase S n) (hilbertToBase S 0))

/-- After identifying the input product with the nonempty factor, the
empty-input union graph is the closed graph of the identity. -/
abbrev emptyInputUnionGraph :
    hilbertScheme S n ⟶ pullback (hilbertToBase S n) (hilbertToBase S n) :=
  pullback.diagonal (hilbertToBase S n)

/-- The closure of the empty-input graph is the Hilbert scheme itself. -/
def emptyInputUnionClosureIso :
    (emptyInputUnionGraph S n).image ≅ hilbertScheme S n :=
  (asIso (emptyInputUnionGraph S n).toImage).symm

end QtSelection.Geometry.MonomialChart.Atlas
