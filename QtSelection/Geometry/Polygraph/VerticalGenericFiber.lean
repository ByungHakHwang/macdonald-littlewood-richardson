import QtSelection.Geometry.Polygraph.CoordinateAxes
import QtSelection.Geometry.Polygraph.SeparatedBaseChange
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# The polygraph over the fraction field of its vertical coordinates
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Polygraph

open MvPolynomial

variable (K : Type*) [Field K] (ι : Type*)

local notation "B" => OrderedRing K ι
local notation "V" => VerticalRing K ι

/-- The nonzero vertical polynomials, viewed in the ordered plane. -/
def verticalDenominators : Submonoid B :=
  (nonZeroDivisors V).map (rename (R := K) (fun i : ι ↦ (i, true))).toRingHom.toMonoidHom

/-- Localize the ordered plane at the nonzero vertical polynomials. -/
abbrev VerticalGenericOrderedRing := Localization (verticalDenominators K ι)


attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (κ : Type*) [Finite ι] [Finite κ]

end QtSelection.Geometry.Polygraph
