import QtSelection.Macdonald
import QtSelection.Hook
import QtSelection.Geometry.TwoPointChart

/-!
# Macdonald coefficients for the union of two single points

The two possible output partitions are the row and the column of length two.
The two-variable coefficient calculation uses the exact vertical Pieri identity.
-/

noncomputable section

namespace QtSelection.Geometry.TwoPointCoefficient

open MvPolynomial PartitionDivision Nat.PartitionVector.Pieri
open QtSelection.Macdonald (CoefficientField)


end QtSelection.Geometry.TwoPointCoefficient
