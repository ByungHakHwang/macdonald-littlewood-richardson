import QtSelection.Geometry.RowPolynomial.BetaRowIndices

/-!
# The selected rows of a Horn index set
-/

noncomputable section

namespace QtSelection.Geometry.RowPolynomials

open QtSelection.LR.Horn RowPolynomial

variable {height : ℕ}

/-- Enumerate the selected Horn rows in the order of the corresponding beta numbers. -/
def selectedHornRows (I : Finset (Fin height)) : Fin I.card ↪ Fin height :=
  Fin.revPerm.toEmbedding.trans (position I).toEmbedding

@[simp] theorem selectedHornRows_val (I : Finset (Fin height)) (i : Fin I.card) :
    (selectedHornRows I i).val = (pi I).betaNumber I.card i :=
  (betaNumber_pi I i).symm

@[simp] theorem selectedHornRows_mem (I : Finset (Fin height)) (i : Fin I.card) :
    selectedHornRows I i ∈ I :=
  position_mem I i.rev

/-- Each selected row inside the diagram's height has a positive row degree. -/
theorem selectedHornRows_degree_pos {R : Type*} [CommRing R] (D : YoungDiagram)
    (rows : RowPolynomials R (D.colLen 0))
    (hDegree : ∀ i, (rows.polynomial i).natDegree = D.rowLen i)
    (I : Finset (Fin (D.colLen 0))) (i : Fin I.card) :
    0 < (rows.polynomial (selectedHornRows I i)).natDegree := by
  rw [hDegree]
  exact YoungDiagram.mem_iff_lt_rowLen.mp
    (YoungDiagram.mem_iff_lt_colLen.mpr (selectedHornRows I i).isLt)

end QtSelection.Geometry.RowPolynomials
