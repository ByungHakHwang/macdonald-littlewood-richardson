import QtSelection.LR.Horn.Spectra.SchubertPieriCoefficients
import QtSelection.LR.Horn.Spectra.SchubertOrderedSplit

/-!
# Horizontal strips in increasing spectral positions

A row diagram changes only the final selected position. Between two
diagrams a horizontal strip means that the corresponding coordinate
intervals are ordered and disjoint.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p d : ℕ}

/-- The increasing selected list of a split is its order embedding. -/
theorem split_inl_eq_orderEmb {q : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    (he : StrictMono fun i ↦ e (.inl i)) :
    (fun i : Fin p ↦ e (.inl i)) = (selectedSpectralSlots e).orderEmbOfFin (card_selectedSpectralSlots e) :=
  Finset.orderEmbOfFin_unique _ (fun i ↦ (mem_selectedSpectralSlots e _).mpr ⟨i, rfl⟩) he

/-- For a row of size `d`, the final position advances by `d` and the
other positions are initial slots. -/
theorem row_slots_of_pi_eq_rowShape (J : Finset (Fin n)) (hJ : J.card = p)
    (hRow : pi J = rowShape d) (i : Fin p) :
    (J.orderEmbOfFin hJ i).val = i.val + (if i.rev.val = 0 then d else 0) := by
  have h := rowLen_pi_add_position J hJ i
  rw [hRow, rowShape_rowLen, add_comm] at h
  exact h.symm

/-- Diagram containment means that the chosen positions increase. -/
theorem slots_le_of_pi_le (I K : Finset (Fin n)) (hI : I.card = p) (hK : K.card = p)
    (h : pi I ≤ pi K) (i : Fin p) : I.orderEmbOfFin hI i ≤ K.orderEmbOfFin hK i := by
  change (I.orderEmbOfFin hI i).val ≤ (K.orderEmbOfFin hK i).val
  have hA := rowLen_pi_add_position I hI i
  have hC := rowLen_pi_add_position K hK i
  have hRow := QtSelection.rowLen_mono h i.rev.val
  omega

/-- The degree increment is the total increase in selected positions. -/
theorem sum_sub_of_pi_card_add (I K : Finset (Fin n)) (hI : I.card = p) (hK : K.card = p)
    (hPos : ∀ i : Fin p, I.orderEmbOfFin hI i ≤ K.orderEmbOfFin hK i)
    (hDegree : (pi K).card = (pi I).card + d) :
    (∑ i : Fin p, ((K.orderEmbOfFin hK i).val - (I.orderEmbOfFin hI i).val)) = d := by
  have hPos' (i : Fin p) : (I.orderEmbOfFin hI i).val ≤ (K.orderEmbOfFin hK i).val := hPos i
  rw [Finset.sum_tsub_distrib _ (fun i _ ↦ hPos' i), sum_positions_eq_card_pi_add I hI, sum_positions_eq_card_pi_add K hK]
  omega

/-- Horizontal interlacing is precisely the condition that the intervals
between corresponding positions are nonempty and pairwise disjoint. -/
theorem horizontalStrip_pi_iff_disjoint_intervals (I K : Finset (Fin n))
    (hI : I.card = p) (hK : K.card = p) :
    HorizontalStrip (pi I) (pi K) ↔
      (∀ i : Fin p, I.orderEmbOfFin hI i ≤ K.orderEmbOfFin hK i) ∧
      Pairwise (fun i j : Fin p ↦ Disjoint
        (Finset.Icc (I.orderEmbOfFin hI i) (K.orderEmbOfFin hK i))
        (Finset.Icc (I.orderEmbOfFin hI j) (K.orderEmbOfFin hK j))) := by
  let a := I.orderEmbOfFin hI
  let c := K.orderEmbOfFin hK
  have hA (i : Fin p) : (pi I).rowLen i.rev.val + i.val = (a i).val := rowLen_pi_add_position I hI i
  have hC (i : Fin p) : (pi K).rowLen i.rev.val + i.val = (c i).val := rowLen_pi_add_position K hK i
  rw [horizontalStrip_iff_interlacedBy, YoungDiagram.interlacedBy_iff]
  change (∀ r, (pi K).rowLen (r + 1) ≤ (pi I).rowLen r ∧ (pi I).rowLen r ≤ (pi K).rowLen r) ↔ _
  constructor
  · intro h
    have hPos (i : Fin p) : a i ≤ c i := by
      change (a i).val ≤ (c i).val
      have hRow := (h i.rev.val).2
      have hIA := hA i
      have hIC := hC i
      omega
    have hSep (i j : Fin p) (hij : i < j) : c i < a j := by
      let k : Fin p := ⟨j.val - 1, by omega⟩
      have hkVal : k.val + 1 = j.val := by dsimp [k]; omega
      have hkRev : k.rev.val = j.rev.val + 1 := by
        rw [Fin.val_rev, Fin.val_rev]
        omega
      have hRow := (h j.rev.val).1
      have hIA := hA j
      have hKC := hC k
      rw [hkRev] at hKC
      have hKA : c k < a j := by
        change (c k).val < (a j).val
        omega
      exact (c.monotone (show i ≤ k from by change i.val ≤ k.val; omega)).trans_lt hKA
    refine ⟨hPos, ?_⟩
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro k hi hj
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hSep i j h).not_ge (hj'.1.trans hi'.2)
    · exact (hSep j i h).not_ge (hi'.1.trans hj'.2)
  · rintro ⟨hPos, hDisjoint⟩ r
    by_cases hr : r < p
    · let j : Fin p := (⟨r, hr⟩ : Fin p).rev
      have hj : j.rev.val = r := by simp [j]
      have hAJ := hA j
      have hCJ := hC j
      rw [hj] at hAJ hCJ
      have hPC : (a j).val ≤ (c j).val := hPos j
      refine ⟨?_, by omega⟩
      by_cases hNext : r + 1 < p
      · let i : Fin p := (⟨r + 1, hNext⟩ : Fin p).rev
        have hi : i.rev.val = r + 1 := by simp [i]
        have hVal : i.val + 1 = j.val := by
          simp only [i, j, Fin.val_rev]
          omega
        have hIJ : i < j := by change i.val < j.val; omega
        have hSep : c i < a j := by
          by_contra! h
          exact (Finset.disjoint_left.mp (hDisjoint hIJ.ne))
            (Finset.mem_Icc.mpr ⟨a.monotone hIJ.le, h⟩)
            (Finset.mem_Icc.mpr ⟨le_rfl, hPos j⟩)
        have hCI := hC i
        rw [hi] at hCI
        change (c i).val < (a j).val at hSep
        omega
      · rw [rowLen_pi_eq_zero K (by omega)]
        exact Nat.zero_le _
    · rw [rowLen_pi_eq_zero I (i := r) (by omega), rowLen_pi_eq_zero K (i := r) (by omega),
        rowLen_pi_eq_zero K (i := r + 1) (by omega)]
      exact ⟨le_rfl, le_rfl⟩

end QtSelection.LR.Horn
