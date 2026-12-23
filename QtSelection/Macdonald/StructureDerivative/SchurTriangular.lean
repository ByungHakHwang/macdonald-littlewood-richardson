import QtSelection.Macdonald.StructureDerivative.DominanceTransport
import QtSelection.Macdonald.StructureDerivative

/-!
# The Schur support of the first-order basis correction

The dominance-lower spans of the monomial basis and Schur basis agree.
This transfers the generic monic dominance normalization to the first-order
Schur coordinates of the regular Macdonald lift.
-/

noncomputable section

namespace QtSelection.Macdonald

open MvPolynomial FirstOrder PartitionDivision.Macdonald YoungDiagram

variable {N d : ℕ}

private theorem prefixRows_succ_of_lt {k : ℕ} (hk : k < N) :
    prefixRows N (k + 1) = insert ⟨k, hk⟩ (prefixRows N k) := by
  ext i
  simp [prefixRows, Fin.ext_iff]
  omega

private theorem prefixRows_full {k : ℕ} (hk : N ≤ k) :
    prefixRows N k = Finset.univ := by
  ext i
  simp [prefixRows, i.isLt.trans_le hk]

/-- Dominance row-prefix sums agree in the two partition representations. -/
theorem prefixSize_partitionIndex (h : d ≤ N) (p : d.Partition) (k : ℕ) :
    prefixSize k (partitionIndex N p) = ((p.parts.sort (· ≥ ·)).take k).sum := by
  rw [← rowLens_ofPartition_eq_sort_parts]
  let D := ofPartition p
  have hlen : D.rowLens.length ≤ N := by
    rw [length_rowLens]
    exact (colLen_zero_le_card _).trans ((card_ofPartition p).le.trans h)
  change prefixSize k (partitionIndex N p) = (D.rowLens.take k).sum
  induction k with
  | zero => simp [prefixSize, prefixRows]
  | succ k ih =>
      by_cases hk : k < N
      · have hpre : prefixSize (k + 1) (partitionIndex N p) =
            D.rowLen k + prefixSize k (partitionIndex N p) := by
          unfold prefixSize
          rw [prefixRows_succ_of_lt hk, Finset.sum_insert]
          · rfl
          · simp [prefixRows]
        rw [hpre, ih]
        by_cases hD : k < D.rowLens.length
        · rw [List.sum_take_succ _ _ hD, get_rowLens]
          omega
        · have hL : D.rowLens.length ≤ k := not_lt.mp hD
          have hz : D.rowLen k = 0 := rowLen_eq_zero_of_colLen_le (by
            simpa only [length_rowLens] using hL)
          rw [hz, zero_add, List.take_of_length_le hL,
            List.take_of_length_le (hL.trans (Nat.le_succ _))]
      · have hk' : N ≤ k := not_lt.mp hk
        have hsame : prefixSize (k + 1) (partitionIndex N p) =
            prefixSize k (partitionIndex N p) := by
          unfold prefixSize
          rw [prefixRows_full hk', prefixRows_full (hk'.trans (Nat.le_succ _))]
        rw [hsame, ih, List.take_of_length_le (hlen.trans hk'),
          List.take_of_length_le (hlen.trans (hk'.trans (Nat.le_succ _)))]

theorem partitionIndex_mem_dominanceLower_iff (h : d ≤ N) (p q : d.Partition) :
    partitionIndex N q ∈ dominanceLowerPartitionVectors (partitionVectorDegree (partitionIndex N p))
      (partitionIndex N p) ↔ TauCeti.StrictlyDominates p q := by
  change (partitionVectorDegree (partitionIndex N q) = _ ∧
    (∀ k, prefixSize k (partitionIndex N q) ≤ prefixSize k (partitionIndex N p)) ∧
    partitionIndex N q ≠ partitionIndex N p) ↔ _
  simp only [degree_partitionIndex h, true_and, prefixSize_partitionIndex h,
    TauCeti.strictlyDominates_iff, TauCeti.dominates_iff]
  exact and_congr_right fun _ => ⟨fun hne he => hne (congrArg (partitionIndex N) he.symm),
    fun hne he => hne ((partitionIndex_injective h) he).symm⟩

private theorem exists_partitionIndex_eq_of_degree (v : Nat.PartitionVector N)
    (hv : partitionVectorDegree v = d) : ∃ p : d.Partition, partitionIndex N p = v := by
  refine ⟨(youngDiagram v).toPartition ((card_youngDiagram_eq_partitionVectorDegree v).trans hv), ?_⟩
  rw [partitionIndex, ofPartition_toPartition, partitionIndex_youngDiagram]

open scoped TauCeti.DominanceOrder in
private theorem mem_span_partitionLower
    (h : d ≤ N) (p : d.Partition) {f : MvPolynomial (Fin N) DiagonalField}
    (hf : f ∈ Submodule.span DiagonalField
      (msymmVec DiagonalField '' dominanceLowerPartitionVectors
        (partitionVectorDegree (partitionIndex N p)) (partitionIndex N p))) :
    f ∈ Submodule.span DiagonalField ((fun q : d.Partition =>
      msymmVec DiagonalField (partitionIndex N q)) '' {q : d.Partition | q < p}) := by
  apply (Submodule.span_le.mpr ?_) hf
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨q, rfl⟩ := exists_partitionIndex_eq_of_degree v
    (hv.1.trans (degree_partitionIndex h p))
  exact Submodule.subset_span ⟨q, (partitionIndex_mem_dominanceLower_iff h p q).mp hv, rfl⟩

private theorem span_strictLower_le_of_triangular {ι R V : Type*}
    [Preorder ι] [WellFoundedLT ι] [Ring R] [AddCommGroup V] [Module R V]
    (m s : ι → V) (htri : ∀ p, s p - m p ∈ Submodule.span R (m '' {q | q < p})) (p : ι) :
    Submodule.span R (m '' {q | q < p}) ≤ Submodule.span R (s '' {q | q < p}) := by
  have hwf : WellFounded (fun x y : ι => x < y) := wellFounded_lt
  have hm (q : ι) : m q ∈ Submodule.span R (s '' {k | k ≤ q}) := by
    induction q using hwf.induction with
    | h q ih =>
      have hS : s q ∈ Submodule.span R (s '' {k | k ≤ q}) :=
        Submodule.subset_span ⟨q, show q ≤ q from le_rfl, rfl⟩
      have hW : Submodule.span R (m '' {k | k < q}) ≤ Submodule.span R (s '' {k | k ≤ q}) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨k, hk, rfl⟩
        have hsub : {l : ι | l ≤ k} ⊆ {l : ι | l ≤ q} :=
          fun _ hle => show _ ≤ q from le_trans hle (le_of_lt hk)
        exact (Submodule.span_mono (Set.image_mono hsub)) (ih k hk)
      simpa only [sub_sub_cancel] using Submodule.sub_mem _ hS (hW (htri q))
  apply Submodule.span_le.mpr
  rintro _ ⟨q, hq, rfl⟩
  have hsub : {k : ι | k ≤ q} ⊆ {k | k < p} :=
    fun _ hk => show _ < p from lt_of_le_of_lt hk hq
  exact (Submodule.span_mono (Set.image_mono hsub)) (hm q)

open scoped TauCeti.DominanceOrder in
/-- The derivative of the actual monic Macdonald basis vector only has Schur
terms strictly lower in dominance. -/
theorem macdonaldJet_snd_mem_span_schurLower (h : d ≤ N) (p : d.Partition) :
    (macdonaldJet (partitionIndex N p)).snd ∈ Submodule.span DiagonalField
      (schurAt N '' {q : d.Partition | TauCeti.StrictlyDominates p q}) := by
  let m (q : d.Partition) := msymmVec DiagonalField (partitionIndex N q)
  let s (q : d.Partition) := schurAt N q
  have htri (q : d.Partition) : s q - m q ∈ Submodule.span DiagonalField
      (m '' {k : d.Partition | TauCeti.StrictlyDominates q k}) := by
    change schurAt N q - m q ∈ _
    rw [← schurVec_partitionIndex h q]
    exact mem_span_partitionLower h q (schurVec_sub_msymmVec_mem_span_dominance (partitionIndex N q))
  have hmono := mem_span_partitionLower h p (macdonaldJet_snd_mem_span_dominance (partitionIndex N p))
  exact span_strictLower_le_of_triangular m s htri p hmono

/-- The first-order Schur coordinates are zero outside strict lower dominance. -/
theorem exists_macdonaldJet_snd_eq_sum_lower (h : d ≤ N) (p : d.Partition) :
    ∃ a : d.Partition → DiagonalField,
      (macdonaldJet (partitionIndex N p)).snd = ∑ q, a q • schurAt N q ∧
      ∀ q, ¬ TauCeti.StrictlyDominates p q → a q = 0 := by
  classical
  let J := {q : d.Partition // TauCeti.StrictlyDominates p q}
  let s (q : J) := schurAt N q.1
  have hm := macdonaldJet_snd_mem_span_schurLower h p
  have hrange : Set.range s = schurAt N '' {q : d.Partition | TauCeti.StrictlyDominates p q} := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q.1, q.2, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
  rw [← hrange] at hm
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun DiagonalField).mp hm
  let a (q : d.Partition) := if hq : TauCeti.StrictlyDominates p q then c ⟨q, hq⟩ else 0
  refine ⟨a, ?_, ?_⟩
  · rw [← hc, ← Fintype.sum_subtype_add_sum_subtype (fun q : d.Partition =>
      TauCeti.StrictlyDominates p q)]
    have hpos (q : J) : a q = c q := by
      change (if hq : TauCeti.StrictlyDominates p q.1 then c ⟨q.1, hq⟩ else 0) = c q
      rw [dite_eq_left q.2]
    have hneg (q : {q : d.Partition // ¬ TauCeti.StrictlyDominates p q}) : a q = 0 := by
      change (if hq : TauCeti.StrictlyDominates p q.1 then c ⟨q.1, hq⟩ else 0) = 0
      rw [dite_eq_right q.2]
    simp only [hpos, hneg, zero_smul, Finset.sum_const_zero, add_zero, s]
    rfl
  · intro q hq
    change (if hq : TauCeti.StrictlyDominates p q then c ⟨q, hq⟩ else 0) = 0
    rw [dite_eq_right hq]

end QtSelection.Macdonald
