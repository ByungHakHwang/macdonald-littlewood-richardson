import QtSelection.Geometry.Character.RowMacdonald
import QtSelection.Geometry.Character.MonomialFrobenius
import QtSelection.Geometry.Column.MonomialFiberTrace
import QtSelection.Geometry.Column.MonomialTransposeFiber
import QtSelection.Geometry.Column.AxisSwapTrace

/-!
# The one-row isospectral fibre and the modified Macdonald polynomial

Transposing the column interchanges its horizontal and vertical weights.
The one-row character is therefore the ordinary coinvariant character at
the horizontal parameter.
-/

noncomputable section

namespace QtSelection.Geometry.Column

open YoungDiagram

/-- The Ferrers diagram of a horizontal row of length `n`. -/
abbrev curvilinearRowDiagram (n : ℕ) : YoungDiagram :=
  (curvilinearColumnDiagram n).transpose

@[simp]
theorem curvilinearRowDiagram_card (n : ℕ) : (curvilinearRowDiagram n).card = n :=
  (card_transpose (curvilinearColumnDiagram n)).trans (curvilinearColumnDiagram_card n)

theorem curvilinearRowDiagram_card_pos {n : ℕ} (hn : 0 < n) :
    0 < (curvilinearRowDiagram n).card :=
  (curvilinearRowDiagram_card n).symm ▸ hn

private theorem mem_curvilinearRow {n i j : ℕ} : (i, j) ∈ curvilinearRowDiagram n ↔ i = 0 ∧ j < n := by
  rw [curvilinearRowDiagram, YoungDiagram.mem_transpose]
  exact (mem_curvilinearColumnDiagram (n := n) (i := j) (j := i)).trans and_comm

/-- The horizontal row is the diagram of the one-part partition. -/
theorem curvilinearRowDiagram_eq_ofPartition_indiscrete (n : ℕ) :
    curvilinearRowDiagram n = ofPartition (Nat.Partition.indiscrete n) := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  rw [mem_curvilinearRow, mem_iff_lt_rowLen, rowLen_ofPartition]
  by_cases hn : n = 0
  · subst n
    simp
  · rw [Nat.Partition.indiscrete_parts hn]
    cases i <;> simp

end QtSelection.Geometry.Column

namespace QtSelection.Geometry.Character

open Column MonomialChart.Atlas MvPolynomial YoungDiagram QtSelection.Macdonald

local instance : Infinite QTField :=
  Infinite.of_injective (fun r : ℚ ↦ algebraMap QTPolynomial QTField (C r))
    ((IsFractionRing.injective QTPolynomial QTField).comp (MvPolynomial.C_injective (Fin 2) ℚ))

private theorem rowPartition_diagramCard (n : ℕ) :
    Nat.Partition.indiscrete (curvilinearRowDiagram n).card = (curvilinearRowDiagram n).toPartition rfl := by
  apply YoungDiagram.ofPartition_injective
  rw [YoungDiagram.ofPartition_toPartition]
  exact (congrArg (fun m ↦ ofPartition (Nat.Partition.indiscrete m)) (curvilinearRowDiagram_card n)).trans
    (curvilinearRowDiagram_eq_ofPartition_indiscrete n).symm

private theorem eval_rowMonomialFiberTracePolynomial {n : ℕ} (hn : 0 < n)
    (σ : Equiv.Perm (OrderedLabel.{0} (curvilinearRowDiagram n).card)) :
    eval (CycleForm.pencilWeights qParameter tParameter⁻¹)
        (monomialIsospectralFiberTracePolynomial QTField (curvilinearRowDiagram n)
          (curvilinearRowDiagram_card_pos hn) σ) =
      columnCoinvariantTraceRatio qParameter
        (monomialLabelPartitionEquiv QTField (curvilinearRowDiagram n) σ.partition) := by
  let μ := curvilinearColumnDiagram n
  let row := curvilinearRowDiagram n
  let e := diagramTransposeLabelEquiv QTField μ
  let φ := monomialIsospectralFiberTransposeEquiv QTField μ
  let a := Units.mk0 qParameter qParameter_ne_zero
  let b := Units.mk0 tParameter⁻¹ (inv_ne_zero tParameter_ne_zero)
  have hs := eval_monomialFiberTracePolynomial_exchangeAxes QTField row μ
    (curvilinearRowDiagram_card_pos hn) (curvilinearColumnDiagram_card_pos hn)
    e φ (monomialIsospectralFiberTransposeEquiv_coordinate QTField μ) σ a b
  change eval (CycleForm.pencilWeights qParameter tParameter⁻¹)
      (monomialIsospectralFiberTracePolynomial QTField (curvilinearRowDiagram n)
        (curvilinearRowDiagram_card_pos hn) σ) =
    eval (CycleForm.pencilWeights tParameter⁻¹ qParameter)
      (monomialIsospectralFiberTracePolynomial QTField μ (curvilinearColumnDiagram_card_pos hn)
        (e.permCongr σ)) at hs
  rw [hs, eval_columnMonomialFiberTracePolynomial QTField hn]
  let down : OrderedLabel.{0} μ.card ≃ Fin μ.card := Equiv.ulift
  let τ := down.permCongr (e.permCongr σ)
  have hp : τ.partition.parts = (monomialLabelPartitionEquiv QTField row σ.partition).parts := by
    rw [monomialLabelPartitionEquiv, partitionDegreeCongr_parts]
    exact (partition_parts_permCongr down (e.permCongr σ)).trans (partition_parts_permCongr e σ)
  change (coinvariantTracePolynomial QTField μ.card τ).eval qParameter =
    columnCoinvariantTraceRatio qParameter (monomialLabelPartitionEquiv QTField row σ.partition)
  unfold columnCoinvariantTraceRatio
  rw [← hp, show row.card = μ.card from card_transpose μ]
  apply eval_coinvariantTracePolynomial_eq_div
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (τ.partition.parts_pos hm).ne'
  exact one_sub_qParameter_pow_ne_zero k

/-- Haiman's Frobenius character identity on the actual monomial fibre of a
positive horizontal row at the parameters `(q,t⁻¹)`. -/
theorem monomialIsospectralFiberFrobeniusCoordinates_row {N n : ℕ} (hn : 0 < n)
    (h : (curvilinearRowDiagram n).card ≤ N) :
    monomialIsospectralFiberFrobeniusCoordinates QTField (curvilinearRowDiagram n)
        (curvilinearRowDiagram_card_pos hn) qParameter tParameter⁻¹ =
      modifiedMacdonaldCoords h ((curvilinearRowDiagram n).toPartition rfl) := by
  classical
  funext p
  rw [← rowPartition_diagramCard, modifiedMacdonaldCoords_row_eq_frobeniusRatio h p]
  let row := curvilinearRowDiagram n
  let E := monomialLabelPartitionEquiv QTField row
  obtain ⟨σ, hσ⟩ := partition_surjective (α := OrderedLabel.{0} row.card) (E.symm p)
  have hp : E σ.partition = p := E.eq_symm_apply.mp hσ
  rw [← hp, monomialIsospectralFiberFrobeniusCoordinates, frobeniusCoefficients,
      frobeniusCoefficients, Equiv.symm_apply_apply,
      monomialIsospectralFiberPartitionTracePolynomial_partition,
      eval_rowMonomialFiberTracePolynomial hn]

end QtSelection.Geometry.Character
