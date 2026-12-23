import QtSelection.Algebra.SelectedColumnDeterminant
import QtSelection.Geometry.RowPolynomial.Resolvent

/-!
# Alternation determinants in row coordinates

Each chosen row contributes one replacement column, at its last cell.
Missing row support makes the determinant vanish. When each replacement
lies in its assigned row, the determinant reads the last coefficients.
-/

noncomputable section

namespace QtSelection.Geometry.RowPolynomial

variable {R ι : Type*} [CommRing R]

/-- Coordinates of the monomial basis grouped in nonempty rows. -/
abbrev NonemptyRowCell (lengthPred : ι → ℕ) := Σ r : ι, Fin (lengthPred r + 1)

variable (lengthPred : ι → ℕ)

local notation "Cell" => NonemptyRowCell lengthPred

variable [Fintype ι] [DecidableEq ι]

variable {S : Type*} [CommRing S] [Nontrivial R]

end QtSelection.Geometry.RowPolynomial
