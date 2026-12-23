import QtSelection.Geometry.Column.TanisakiOrbitComparison
import QtSelection.Geometry.Column.TanisakiOrbitCycleCount
import QtSelection.Geometry.Column.TanisakiOrbitKernel
import QtSelection.Geometry.Character.SchurOmegaSupport
import QtSelection.Geometry.Character.MacdonaldFormula

/-!
# The ungraded Frobenius characteristic of the Tanisaki quotient

The orbit comparison transports the trace on the coalesced fibre to the
trace on row assignments. Extracting its cycle-index coefficient in the
ordinary Cauchy kernel gives the complete symmetric product.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MvPolynomial YoungDiagram
open QtSelection.Macdonald
open scoped TauCeti.DominanceOrder

variable (K : Type u) [Field K] (μ : YoungDiagram)

private abbrev tanisakiLabels (_ : Type u) := OrderedLabel.{u} μ.card

local notation "Labels" => tanisakiLabels μ K

variable [CharZero K]

end QtSelection.Geometry.Character
