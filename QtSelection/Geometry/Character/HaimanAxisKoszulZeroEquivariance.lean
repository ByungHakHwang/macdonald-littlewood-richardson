import QtSelection.Geometry.Character.HaimanAxisKoszulZero
import QtSelection.Geometry.Character.HaimanAxisKoszulAction
import QtSelection.Geometry.Character.KoszulExteriorZeroAction

/-!
# The horizontal-zero homology identification is equivariant
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas

variable (K : Type) [Field K] (μ : YoungDiagram)

private abbrev orderedLabels (n : ℕ) : Type := OrderedLabel.{0} n

local notation "L" => orderedLabels μ.card
local notation "F" => monomialIsospectralFiberRing K μ
local notation "C₀" => monomialAxisKoszulComplex K μ false
local notation "I" => Column.monomialFiberHorizontalIdeal K μ

local instance : AddCommGroup ((C₀).cycles 0) :=
  Submodule.addCommGroup (R := K) (M := monomialAxisKoszulTerm K μ 0) ((C₀).cycles 0)

local instance : Module K ((C₀).cycles 0) :=
  Submodule.module (R := K) (M := monomialAxisKoszulTerm K μ 0) ((C₀).cycles 0)

/-- The term in exterior degree zero is the fibre algebra. -/
def monomialAxisKoszulTermZeroEquiv : monomialAxisKoszulTerm K μ 0 ≃ₗ[K] F :=
  ((Koszul.gradeBaseChangeEquiv (R := K) (ι := L) F 0).trans
    Koszul.gradeZeroEquiv).restrictScalars K

/-- The exterior factor in degree zero is trivial, leaving the action
on fibre coefficients. -/
theorem monomialAxisKoszulTermZeroEquiv_action (hμ : 0 < μ.card) (a b : Kˣ)
    (axis : Bool) (σ : Equiv.Perm L) (x : monomialAxisKoszulTerm K μ 0) :
    monomialAxisKoszulTermZeroEquiv K μ (monomialAxisKoszulTermMap K μ hμ a b axis σ 0 x) =
      monomialFiberScaleRelabel K μ a b σ (monomialAxisKoszulTermZeroEquiv K μ x) := by
  let f := monomialFiberScaleRelabel K μ a b σ
  let g := Koszul.gradeMap K L 0 (axisKoszulCoordinateMap K L σ (CycleForm.pencilWeights (a : K) (b : K) axis))
  change Koszul.gradeZeroEquiv (Koszul.gradeBaseChangeEquiv F 0
    (TensorProduct.map f.toLinearMap g x)) =
    f (Koszul.gradeZeroEquiv (Koszul.gradeBaseChangeEquiv F 0 x))
  rw [show g = LinearMap.id from Koszul.gradeMap_zero _, Koszul.gradeBaseChangeEquiv_mapCoefficients]
  simp only [Koszul.gradeZeroEquiv_apply, Koszul.gradeMapCoefficients_val, Finsupp.mapRange_apply]

theorem monomialHorizontalKoszulHomologyZeroEquiv_mk (z : (C₀).cycles 0) :
    monomialHorizontalKoszulHomologyZeroEquiv K μ (Submodule.Quotient.mk z) =
      Ideal.Quotient.mk I (monomialAxisKoszulTermZeroEquiv K μ z.val) := by
  unfold monomialHorizontalKoszulHomologyZeroEquiv
  rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ z

/-- Under the horizontal-zero homology identification, the action on a
class is exactly the action on its fibre coefficient modulo the horizontal
coordinate ideal. -/
theorem monomialHorizontalKoszulHomologyZeroEquiv_onHomology_mk (hμ : 0 < μ.card) (a b : Kˣ)
    (σ : Equiv.Perm L) (z : (C₀).cycles 0) :
    monomialHorizontalKoszulHomologyZeroEquiv K μ
      ((monomialAxisKoszulAction K μ hμ a b false σ).onHomology 0 (Submodule.Quotient.mk z)) =
      Ideal.Quotient.mk I (monomialFiberScaleRelabel K μ a b σ (monomialAxisKoszulTermZeroEquiv K μ z.val)) := by
  let A := monomialAxisKoszulAction K μ hμ a b false σ
  change monomialHorizontalKoszulHomologyZeroEquiv K μ (Submodule.Quotient.mk (A.onCycles 0 z)) = _
  rw [monomialHorizontalKoszulHomologyZeroEquiv_mk]
  exact congrArg (Ideal.Quotient.mk I) (monomialAxisKoszulTermZeroEquiv_action K μ hμ a b false σ z.val)

end QtSelection.Geometry.Character
