import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.AlternantAxisFlat
import QtSelection.Geometry.Polygraph.BlockAlternatingFlat

/-!
# From polygraph flatness to the vertical regular sequence
-/

noncomputable section

open MvPolynomial RingTheory.Sequence

universe u

namespace QtSelection.Geometry.Polygraph

open QtSelection.Geometry.MonomialChart.Atlas

variable (K : Type u) [Field K] [CharZero K] (n : ℕ)

private abbrev blockOrderedLabel (_ : Type u) (n : ℕ) := OrderedLabel.{u} n

local notation "L" => blockOrderedLabel K n
local notation "V" => VerticalRing K L
local notation "V₀" => MvPolynomial (Fin n) K
local notation "B" => OrderedCoordinateRing K n
local notation "J" => orderedAlternatingIdeal K n

attribute [local instance] verticalAlgebraOfOrderedLabels orderedVerticalAlgebra

/-- Change from the original label type to the standard order on the
vertical coefficient ring. -/
def orderedVerticalLabelEquiv : V₀ ≃ₐ[K] V :=
  renameEquiv K (Equiv.ulift : L ≃ Fin n).symm

local instance : Algebra V₀ V :=
  (orderedVerticalLabelEquiv K n).toRingEquiv.toRingHom.toAlgebra

/-- Flatness of the actual ordered alternating ideal power with coefficients
indexed by the standard list of coordinates. -/
theorem orderedAlternatingIdeal_pow_flat_standardCoefficients_of_polygraph (d : ℕ)
    [Module.Flat V (CoordinateRing K L (Fin d × L))] :
    Module.Flat V₀ ↥(J ^ d : Ideal B) := by
  let e : V₀ ≃ₐ[V₀] V := AlgEquiv.ofRingEquiv
    (f := (orderedVerticalLabelEquiv K n).toRingEquiv) fun v ↦ by rw [Algebra.algebraMap_self_apply]; rfl
  let : Module.Flat V₀ V := Module.Flat.of_linearEquiv e.symm.toLinearEquiv
  let : IsScalarTower V₀ V B := IsScalarTower.of_algebraMap_eq fun p ↦ by
    change Column.verticalPolynomialInclusion K n p =
      rename (fun i : L ↦ (i, true)) (rename (Equiv.ulift : L ≃ Fin n).symm p)
    rw [rename_rename]
    rfl
  let : IsScalarTower V₀ V ↥(J ^ d : Ideal B) :=
    ⟨fun a b m ↦ Subtype.ext (smul_assoc a b m.val)⟩
  let : Module.Flat V ↥(J ^ d : Ideal B) := orderedAlternatingIdeal_pow_flat_of_polygraph K n d
  exact Module.Flat.trans V₀ V _

private theorem orderedAlternatingIdeal_powers_flat_standardCoefficients_of_polygraphs
    (hflat : ∀ d : ℕ, Module.Flat V (CoordinateRing K L (Fin d × L))) :
    ∀ d : ℕ, Module.Flat V₀ ↥(J ^ d : Ideal B) := by
  intro d
  let : Module.Flat V (CoordinateRing K L (Fin d × L)) := hflat d
  exact orderedAlternatingIdeal_pow_flat_standardCoefficients_of_polygraph K n d

variable [Algebra ℚ K] [IsAlgClosed K]
    (D : FerrersIndex.{u} n) (hn : 0 < n)

attribute [local instance] reducedOrderedChartVerticalAlgebra

include hn in
/-- Haiman's polygraph flatness input implies vertical flatness of the
actual isospectral Ferrers chart. -/
theorem reducedOrderedChart_flat_vertical_of_polygraphs
    (hflat : ∀ d : ℕ, Module.Flat V (CoordinateRing K L (Fin d × L))) :
    Module.Flat V₀ (reducedOrderedChartRing K D) :=
  reducedOrderedChart_flat_vertical_of_alternatingIdealPowers K D hn
    (orderedAlternatingIdeal_powers_flat_standardCoefficients_of_polygraphs K n hflat)

include hn in
/-- The actual vertical coordinates are regular at every point of their common
zero locus once the corresponding polygraphs are flat. -/
theorem orderedChartVerticalEquation_isRegular_atPrime_of_polygraphs
    (hflat : ∀ d : ℕ, Module.Flat V (CoordinateRing K L (Fin d × L)))
    (P : Ideal (reducedOrderedChartRing K D)) [P.IsPrime]
    (hP : orderedChartAxisIdeal K D true ≤ P) :
    IsRegular (Localization.AtPrime P)
      ((List.ofFn (orderedChartAxisEquation K D true)).map
        (algebraMap (reducedOrderedChartRing K D) (Localization.AtPrime P))) :=
  orderedChartVerticalEquation_isRegular_atPrime_of_alternatingIdealPowers K D hn
    (orderedAlternatingIdeal_powers_flat_standardCoefficients_of_polygraphs K n hflat) P hP

end QtSelection.Geometry.Polygraph
