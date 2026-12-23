import QtSelection.Geometry.Character.ColumnTraceMacdonald
import QtSelection.Geometry.Character.MonomialFrobenius
import QtSelection.Geometry.Column.MonomialFiberTrace

/-!
# The one-column isospectral fibre and the modified Macdonald polynomial
-/

noncomputable section

namespace QtSelection.Geometry.Character

open Column MonomialChart.Atlas MvPolynomial YoungDiagram

local instance : Infinite QTField :=
  Infinite.of_injective (fun r : ℚ ↦ algebraMap QTPolynomial QTField (C r))
    ((IsFractionRing.injective QTPolynomial QTField).comp (MvPolynomial.C_injective (Fin 2) ℚ))

private theorem columnPartition_diagramCard (n : ℕ) :
    columnPartition (curvilinearColumnDiagram n).card = (curvilinearColumnDiagram n).toPartition rfl := by
  apply YoungDiagram.ofPartition_injective
  rw [ofPartition_columnPartition, YoungDiagram.ofPartition_toPartition]
  exact congrArg curvilinearColumnDiagram (curvilinearColumnDiagram_card n)

private theorem columnLabelPartition_permCongr {n : ℕ}
    (σ : Equiv.Perm (OrderedLabel.{0} (curvilinearColumnDiagram n).card)) :
    monomialLabelPartitionEquiv QTField (curvilinearColumnDiagram n) σ.partition =
      partitionDegreeCongr (Fintype.card_fin _)
        ((Equiv.ulift : OrderedLabel.{0} (curvilinearColumnDiagram n).card ≃ Fin _).permCongr σ).partition := by
  apply Nat.Partition.ext
  rw [monomialLabelPartitionEquiv, partitionDegreeCongr_parts, partitionDegreeCongr_parts]
  exact (partition_parts_permCongr Equiv.ulift σ).symm

/-- Haiman's Frobenius character identity on the actual monomial fibre of
a positive vertical column, at the parameters `(q,t⁻¹)`. -/
theorem monomialIsospectralFiberFrobeniusCoordinates_column {N n : ℕ} (hn : 0 < n)
    (h : (curvilinearColumnDiagram n).card ≤ N) :
    monomialIsospectralFiberFrobeniusCoordinates QTField (curvilinearColumnDiagram n)
        (curvilinearColumnDiagram_card_pos hn) qParameter tParameter⁻¹ =
      modifiedMacdonaldCoords h ((curvilinearColumnDiagram n).toPartition rfl) := by
  classical
  funext p
  let μ := curvilinearColumnDiagram n
  let E := monomialLabelPartitionEquiv QTField μ
  obtain ⟨σ, hσ⟩ := partition_surjective (α := OrderedLabel.{0} μ.card) (E.symm p)
  have hp : E σ.partition = p := E.eq_symm_apply.mp hσ
  rw [← hp]
  rw [monomialIsospectralFiberFrobeniusCoordinates, frobeniusCoefficients, Equiv.symm_apply_apply,
    monomialIsospectralFiberPartitionTracePolynomial_partition]
  rw [eval_columnMonomialFiberTracePolynomial QTField hn]
  let τ := (Equiv.ulift : OrderedLabel.{0} μ.card ≃ Fin μ.card).permCongr σ
  have hZ : partitionZ (E σ.partition) = partitionZ τ.partition := by
    change partitionZ (monomialLabelPartitionEquiv QTField (curvilinearColumnDiagram n) σ.partition) = _
    rw [columnLabelPartition_permCongr σ, partitionDegreeCongr_partitionZ]
  rw [hZ, ← modifiedMacdonaldCoords_column_eq_coinvariantTracePolynomial h τ,
      columnPartition_diagramCard, ← columnLabelPartition_permCongr σ]

end QtSelection.Geometry.Character
