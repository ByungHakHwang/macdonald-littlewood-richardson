import QtSelection.Geometry.Character.HaimanAxisKoszulTerms
import QtSelection.Geometry.Character.KoszulBaseChange
import QtSelection.Geometry.Character.EulerPoincare

/-!
# The one-axis coordinate Koszul complex on a monomial fibre

The differential uses the actual labelled coordinates on the chosen
axis. Its terms are the ones in the one-axis Frobenius trace identity.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas

variable (K : Type) [Field K] (μ : YoungDiagram)

private abbrev orderedLabels (n : ℕ) : Type := OrderedLabel.{0} n

local notation "L" => orderedLabels μ.card
local notation "F" => monomialIsospectralFiberRing K μ

private abbrev axisKoszulBaseChange (r : ℕ) :
    monomialAxisKoszulTerm K μ r ≃ₗ[K] Koszul.grade F L r :=
  (Koszul.gradeBaseChangeEquiv (R := K) (ι := L) F r).restrictScalars K

/-- The one-axis Koszul complex whose equations are the labelled coordinates
in the actual isospectral fibre. -/
def monomialAxisKoszulComplex (axis : Bool) :
    LinearChain K (monomialAxisKoszulTerm K μ) where
  differential r := (axisKoszulBaseChange K μ r).symm.toLinearMap.comp
    (((Koszul.gradeBoundary (fun i : L ↦ monomialIsospectralFiberCoordinate K μ (i, axis)) r).restrictScalars
      K).comp (axisKoszulBaseChange K μ (r + 1)).toLinearMap)
  differential_squared_zero r z := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.restrictScalars_apply,
      LinearEquiv.apply_symm_apply]
    rw [← LinearMap.comp_apply, Koszul.gradeBoundary_comp, LinearMap.zero_apply, map_zero]

private theorem grade_above_card_eq_zero {r : ℕ} (hr : μ.card < r) (z : Koszul.grade F L r) :
    z = 0 := by
  apply Subtype.ext
  ext s
  have hCard : Fintype.card L = μ.card := by simp
  have hlt : Fintype.card L < r := by rwa [hCard]
  have hS : s.card ≠ r := ne_of_lt ((Finset.card_le_univ s).trans_lt hlt)
  exact Finsupp.notMem_support_iff.mp fun hs ↦ hS (z.property hs)

/-- The incoming differential above the last possible exterior degree
vanishes for every complex on these terms. -/
theorem monomialAxisKoszulComplex_differential_top
    (C : LinearChain K (monomialAxisKoszulTerm K μ)) :
    C.differential μ.card = 0 := by
  apply TensorProduct.ext'
  intro a z
  have hz' := grade_above_card_eq_zero K μ (Nat.lt_succ_self μ.card)
    (axisKoszulBaseChange K μ (μ.card + 1) (a ⊗ₜ[K] z))
  have hz : a ⊗ₜ[K] z = 0 := (axisKoszulBaseChange K μ (μ.card + 1)).injective
    (hz'.trans (map_zero _).symm)
  rw [hz, map_zero, LinearMap.zero_apply]

end QtSelection.Geometry.Character
