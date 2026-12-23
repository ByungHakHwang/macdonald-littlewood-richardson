import QtSelection.LR.Horn.Spectra.SchubertOrderedPivotTopology
import QtSelection.LR.Horn.Spectra.SchubertPieriGapTopology

/-!
# A Grassmannian chart for separated horizontal pivots

The independent small-cell and gap coordinates parametrize the weak
Schubert condition on the open pivot chart, jointly with its invertible
moving matrix frame.
-/

noncomputable section

open Topology
open scoped Matrix

namespace QtSelection.LR.Horn


variable {n p : ℕ}

variable (T : Finset (Fin n)) (hT : T.card = p) (s : Fin p → Fin n)

end QtSelection.LR.Horn
