module

public import QtSelection.Algebra.RegularMaximalProjectiveDimension
public import QtSelection.Algebra.RegularLocalParameters
public import Mathlib.Algebra.Category.ModuleCat.Ext.Baer

/-!
# Self-injective dimension of a regular local ring
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace QtSelection.Algebra

universe u

/-- The structure module of a regular local ring has injective dimension
bounded above by any natural-number bound for its Krull dimension. -/
theorem hasInjectiveDimensionLE_self_of_isRegularLocalRing {R : Type u} [CommRing R]
    [IsRegularLocalRing R] (d : ℕ) (hd : ringKrullDim R ≤ (d : WithBot ℕ∞)) :
    HasInjectiveDimensionLE (ModuleCat.of R R) d := by
  obtain ⟨xs, hx, hreg, hdim⟩ := exists_regular_maximalIdeal_of_isRegularLocalRing (R := R)
  have hLength : xs.length ≤ d := by exact_mod_cast hdim.trans_le hd
  apply ModuleCat.hasInjectiveDimensionLE_of_quotients
  intro J
  let N := ModuleCat.of R (Shrink.{u} (R ⧸ J))
  let : Module.Finite R N := Module.Finite.equiv (Shrink.linearEquiv R (R ⧸ J)).symm
  let : HasProjectiveDimensionLE N xs.length :=
    hasProjectiveDimensionLE_length_of_regular_maximalIdeal xs hx hreg N
  exact HasProjectiveDimensionLT.subsingleton N (xs.length + 1) (d + 1)
    (Nat.succ_le_succ hLength) (ModuleCat.of R R)

end QtSelection.Algebra
