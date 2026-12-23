import QtSelection.Algebra.Rees.ChartFlat
import QtSelection.Geometry.Column.VariableRegular
import QtSelection.Geometry.Column.VerticalPolynomial
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.AlternantProjCharts
import QtSelection.Geometry.Punctual.OrderedAxisRegularity

/-!
# Vertical flatness of the isospectral Ferrers charts

Flatness of all alternating ideal powers gives flatness on every actual
Ferrers chart. The vertical coordinate equations are then regular along
the fiber at the vertical origin.
-/

noncomputable section

open MvPolynomial RingTheory.Sequence

namespace QtSelection.Geometry.MonomialChart.Atlas

open QtSelection.Algebra.Rees

universe u

variable (K : Type u) [Field K] {n : ℕ}

local notation "V" => MvPolynomial (Fin n) K
local notation "B" => OrderedCoordinateRing K n
local notation "I" => orderedAlternatingIdeal K n

/-- The action of the original vertical variables on the ordered polynomial ring. -/
abbrev orderedVerticalAlgebra : Algebra V B :=
  (Column.verticalPolynomialInclusion K n).toRingHom.toAlgebra

attribute [local instance] orderedVerticalAlgebra

variable (D : FerrersIndex.{u} n)

local notation "A" => reducedOrderedChartRing K D
local notation "δ" => orderedPolynomialAlternant K (ferrersWords D)

/-- The action of the original vertical variables on the actual Ferrers chart. -/
abbrev reducedOrderedChartVerticalAlgebra : Algebra V A :=
  ((reducedOrderedChartOrderedHom K D).comp (algebraMap V B)).toAlgebra

attribute [local instance] reducedOrderedChartVerticalAlgebra

@[simp]
theorem reducedOrderedChartVertical_algebraMap_X (i : Fin n) :
    algebraMap V A (X i) = orderedChartAxisEquation K D true i := by
  change reducedOrderedChartOrderedHom K D (Column.verticalPolynomialInclusion K n (X i)) = _
  rw [Column.verticalPolynomialInclusion, MvPolynomial.rename_X]
  rfl

variable [Algebra ℚ K] [IsAlgClosed K] (hn : 0 < n)

include hn

/-- The actual reduced Ferrers chart is flat over the original vertical
variables if all powers of the alternating ideal are flat over them. -/
theorem reducedOrderedChart_flat_vertical_of_alternatingIdealPowers
    (hflat : ∀ m : ℕ, Module.Flat V ↥(I ^ m : Ideal B)) :
    Module.Flat V A := by
  let C := chartAlgebra I δ
  let e₀ : A ≃+* C := reducedOrderedChartAlternatingBlowupEquiv K D hn
  let e : A ≃ₐ[V] C := AlgEquiv.ofRingEquiv (f := e₀) <| by
    intro v
    change e₀ (reducedOrderedChartOrderedHom K D (algebraMap V B v)) = algebraMap V C v
    rw [IsScalarTower.algebraMap_apply V B C]
    exact reducedOrderedChartAlternatingBlowupEquiv_ordered K D hn _
  let : Module.Flat V C := flat_chartAlgebra_of_flat_powers I δ
    (orderedPolynomialFerrersAlternant_mem_alternatingIdeal K D)
    (orderedPolynomialFerrersAlternant_ne_zero K D hn) hflat
  exact Module.Flat.of_linearEquiv e.toLinearEquiv

/-- The ordered vertical variables form a weakly regular sequence on each
actual Ferrers chart under flatness of the alternating ideal powers. -/
theorem orderedChartVerticalEquation_isWeaklyRegular_of_alternatingIdealPowers
    (hflat : ∀ m : ℕ, Module.Flat V ↥(I ^ m : Ideal B)) :
    IsWeaklyRegular A (List.ofFn (orderedChartAxisEquation K D true)) := by
  let : Module.Flat V A := reducedOrderedChart_flat_vertical_of_alternatingIdealPowers K D hn hflat
  have hreg := (Column.mvPolynomial_X_isWeaklyRegular K n).of_flat (S := A)
  simpa only [List.map_ofFn, Function.comp_def, reducedOrderedChartVertical_algebraMap_X] using hreg

/-- At every prime on the vertical origin fiber, the ordered vertical
coordinate sequence is regular under flatness of the alternating ideal powers. -/
theorem orderedChartVerticalEquation_isRegular_atPrime_of_alternatingIdealPowers
    (hflat : ∀ m : ℕ, Module.Flat V ↥(I ^ m : Ideal B))
    (P : Ideal A) [P.IsPrime] (hP : orderedChartAxisIdeal K D true ≤ P) :
    IsRegular (Localization.AtPrime P) ((List.ofFn (orderedChartAxisEquation K D true)).map
      (algebraMap A (Localization.AtPrime P))) := by
  apply (orderedChartVerticalEquation_isWeaklyRegular_of_alternatingIdealPowers K D hn hflat)
    |>.isRegular_of_isLocalization_of_mem (Localization.AtPrime P) P
  intro x hx
  apply hP
  rw [orderedChartAxisIdeal_eq_ofList]
  exact Ideal.subset_span hx

end QtSelection.Geometry.MonomialChart.Atlas
