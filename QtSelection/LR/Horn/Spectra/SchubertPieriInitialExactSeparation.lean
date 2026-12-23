import QtSelection.LR.Horn.Spectra.SchubertPieriInitialCount

/-!
# Exact successor positions separate the initial branches

At any unchanged pivot, the exact successor has only the preceding
coordinates in its next smaller tail. This distinguishes every pair
of different one-step successors.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev Frames (k n : ℕ) := Fin k × Fin n × Fin n → ℂ
private abbrev Vec (n : ℕ) := Fin n → ℂ

/-- The rank of a reversed tail equals the corresponding exact head
prefix count. -/
theorem finrank_pieriReverseTail_eq_card_position (W : Submodule ℂ (Vec n)) (u : Fin n) :
    Module.finrank ℂ ↥(W.map (pieriReverseRead n) ⊓ pieriTail ℂ n u.val) =
      (flagPosition W (coordinateHead n) ∩ spectralPrefix n (u.rev.val+1)).card := by
  let T := LinearEquiv.piCongrLeft' ℂ (fun _ : Fin n ↦ ℂ) Fin.revPerm
  have hT : T.toLinearMap = pieriReverseRead n := by
    apply LinearMap.ext
    intro v
    rfl
  rw [← coordinateHead_map_pieriReverseRead_eq_pieriTail u, ← hT, ← Submodule.map_inf _ T.injective,
    LinearEquiv.finrank_map_eq]
  exact finrank_inf_eq_card_flagPosition_prefix _ _ (monotone_coordinateHead n) finrank_coordinateHead _
    (Nat.succ_le_of_lt u.rev.isLt)

/-- Exactness of the successor head position implies the rank separation
used in the initial four-frame count. -/
theorem initialPieriBranchesSeparate_of_exactPositions
    (K : Fin 4 → Finset (Fin n)) (x : Frames 3 n) (a : Fin p → Fin n) (O : Finset (Fin n))
    (hExact : ∀ j (W : InitialPieriBranchFiber K x a O j),
      ∃ b : Fin p → Fin n, StrictAnti b ∧
        (∀ i ≠ j, b i = a i) ∧
        flagPosition (W.val.map (parameterFrameMatrix x 1).mulVecLin) (coordinateHead n) =
          pieriWordHeadPositions b) :
    InitialPieriBranchesSeparate K x a O := by
  intro j W i hi
  obtain ⟨b,hb,hUnchanged,hPos⟩ := hExact j W
  let V := W.val.map (parameterFrameMatrix x 1).mulVecLin
  change Module.finrank ℂ ↥(V.map (pieriReverseRead n) ⊓ pieriTail ℂ n ((a i).val+1)) ≤ i.val
  have hSame : b i = a i := hUnchanged i hi
  by_cases hEnd : (a i).val+1 < n
  · let q : Fin n := ⟨(a i).val+1,hEnd⟩
    change Module.finrank ℂ ↥(V.map (pieriReverseRead n) ⊓ pieriTail ℂ n q.val) ≤ i.val
    have hInj : Function.Injective (fun k : Fin p ↦ (b k).rev) := Fin.rev_injective.comp hb.injective
    rw [finrank_pieriReverseTail_eq_card_position,show flagPosition V _ = _ from hPos,pieriWordHeadPositions,
      card_prefix_image _ hInj]
    have hSub : (Finset.univ.filter fun j : Fin p ↦ (b j).rev.val < q.rev.val+1) ⊆ Finset.Iio i := by
      intro k hk
      apply Finset.mem_Iio.mpr
      by_contra! hki
      have hB : b k ≤ a i := hSame ▸ hb.antitone hki
      have hRel := (Finset.mem_filter.mp hk).2
      have hQ : q ≤ b k := Fin.rev_le_rev.mp (Nat.lt_succ_iff.mp hRel)
      have hh := hQ.trans hB
      change (a i).val+1 ≤ (a i).val at hh
      omega
    exact (Finset.card_le_card hSub).trans_eq (Fin.card_Iio i)
  · have hZero : pieriTail ℂ n ((a i).val+1) = ⊥ := by
      ext v
      rw [mem_pieriTail ℂ,Submodule.mem_bot]
      constructor
      · intro h
        funext u
        exact h u (u.isLt.trans_le (Nat.le_of_not_gt hEnd))
      · rintro rfl u _
        rfl
    rw [hZero,inf_bot_eq,finrank_bot]
    exact Nat.zero_le _

end QtSelection.LR.Horn
