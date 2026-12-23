import QtSelection.Macdonald.StructureDerivative.SchurTriangular
import PartitionDivision.TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# Conjugation in the stable partition indices

The transpose of a partition diagram turns the lengths of the given rows
into their occupancy counts by column. The same formulas determine the
leading monomial and the upper bounds for the row prefixes of an elementary
symmetric product.
-/


noncomputable section

namespace QtSelection.Macdonald

open MvPolynomial YoungDiagram PartitionDivision.Macdonald

variable {N d : ℕ}

private theorem rowLens_asParts (p : d.Partition) :
    ((ofPartition p).rowLens : Multiset ℕ) = p.parts := by
  rw [rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]

private theorem col_filter_row (k i : ℕ) :
    ((Finset.range k).filter fun j => j = i).card = if i < k then 1 else 0 := by
  rw [Finset.range_filter_eq]
  split_ifs <;> simp

private theorem card_filter_parts_eq_sum_filter_row (p : d.Partition) (i : ℕ) :
    (p.parts.filter (i < ·)).card =
      ∑ j ∈ Finset.range ((ofPartition p).colLen 0), if i < (ofPartition p).rowLen j then 1 else 0 := by
  rw [← rowLens_asParts p]
  let D := ofPartition p
  change (((D.rowLens : List ℕ) : Multiset ℕ).filter (i < ·)).card = _
  rw [YoungDiagram.rowLens, Multiset.filter_coe, Multiset.coe_card, List.filter_map, List.length_map]
  have h (l : List ℕ) : (l.filter (fun j => decide (i < D.rowLen j))).length =
      (l.map fun j => if i < D.rowLen j then 1 else 0).sum := by
    induction l with
    | nil => simp
    | cons j l ih =>
      by_cases hj : i < D.rowLen j <;> simp [hj, ih, Nat.add_comm]
  change (List.filter (fun j => decide (i < D.rowLen j))
    (List.range (D.colLen 0))).length = _
  rw [h, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- The sorted exponent of the elementary product in position `i` counts the
parts of the elementary index strictly bigger than `i`. -/
theorem partitionIndex_conjugate_apply (p : d.Partition) (i : Fin N) :
    partitionIndex N p.conjugate i = (p.parts.filter ((i : ℕ) < ·)).card := by
  rw [partitionIndex, partitionVectorOfDiagram_apply, ofPartition_conjugate,
    rowLen_transpose, colLen_eq_card, col, card_filter_cells _ _
      (N := (ofPartition p).colLen 0) le_rfl, card_filter_parts_eq_sum_filter_row]
  exact Finset.sum_congr rfl fun j _ => col_filter_row _ _

/-- Conjugation reverses strict dominance on ordinary partitions. -/
theorem strictlyDominates_conjugate_iff (p q : d.Partition) :
    TauCeti.StrictlyDominates p.conjugate q.conjugate ↔ TauCeti.StrictlyDominates q p := by
  rw [TauCeti.strictlyDominates_iff, TauCeti.strictlyDominates_iff,
    TauCeti.conjugate_dominates_conjugate_iff]
  have hne : p.conjugate ≠ q.conjugate ↔ q ≠ p := by
    constructor
    · intro hn h
      subst q
      exact hn rfl
    · intro hn h
      exact hn (by
        simpa only [Nat.Partition.conjugate_conjugate] using
          congrArg Nat.Partition.conjugate h.symm)
  exact and_congr_right (fun _ => hne)

/-- The choice of permutation identifying the finite alphabet does not change
the coefficient at the corresponding sorted partition monomial. -/
theorem coeff_partWeight_fin {K : Type*} [CommSemiring K] {f : MvPolynomial (Fin N) K}
    (hf : f.IsSymmetric) (p : d.Partition) :
    f.coeff (TauCeti.partWeight (Fin N) p) =
      f.coeff (partitionVectorFinsupp (partitionIndex N p)) := by
  let e : Equiv.Perm (Fin N) := (Fintype.equivFin (Fin N)).trans (finCongr (Fintype.card_fin N))
  have hperm : (partitionVectorFinsupp (partitionIndex N p)).mapDomain e.symm =
      TauCeti.partWeight (Fin N) p := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm, TauCeti.partWeight_apply,
      partitionVectorFinsupp_apply, partitionIndex, partitionVectorOfDiagram_apply]
    rfl
  rw [← hperm]
  conv_lhs => rw [← hf e.symm]
  exact coeff_rename_mapDomain _ e.symm.injective _ _

/-- The monomial basis vector in the multiset presentation agrees with the padded
row-vector presentation in a stable alphabet. -/
theorem coe_msymmBasis_stable {K : Type*} [CommSemiring K] (h : d ≤ N)
    (p : {p : d.Partition // p.parts.card ≤ Fintype.card (Fin N)}) :
    (TauCeti.msymmBasis (Fin N) K d p : MvPolynomial (Fin N) K) =
      msymmVec K (partitionIndex N p.1) := by
  classical
  let v : TauCeti.symmetricHomogeneousSubmodule (Fin N) K d :=
    ⟨msymmVec K (partitionIndex N p.1), TauCeti.mem_symmetricHomogeneousSubmodule.mpr
      ⟨msymmVec_isSymmetric K _, by
        simpa only [degree_partitionIndex h] using isHomogeneous_msymmVec K (partitionIndex N p.1)⟩⟩
  change (TauCeti.msymmBasis (Fin N) K d p : MvPolynomial (Fin N) K) = (v : MvPolynomial (Fin N) K)
  apply congrArg Subtype.val
  apply (TauCeti.msymmBasis (Fin N) K d).repr.injective
  ext q
  rw [Module.Basis.repr_self, Finsupp.single_apply, TauCeti.msymmBasis_repr_apply,
    coeff_partWeight_fin (msymmVec_isSymmetric K _), coeff_msymmVec_partitionVectorFinsupp]
  have heq : partitionIndex N q.1 = partitionIndex N p.1 ↔ q = p :=
    (partitionIndex_injective h).eq_iff.trans Subtype.val_injective.eq_iff
  by_cases hpq : p = q
  · subst q
    simp
  · simp [heq, hpq, Ne.symm hpq]

end QtSelection.Macdonald
