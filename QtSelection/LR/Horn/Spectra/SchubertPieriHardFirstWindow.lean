import QtSelection.LR.Horn.Spectra.SchubertPieriHardFirstFiber
import QtSelection.LR.Horn.Spectra.SchubertPieriOmittedRows

/-!
# The first branch for the nested omitted windows

The actual omitted window consists of consecutive ambient rows before
saturation. At saturation all coordinates above the greatest original
pivot are omitted, so the first successor has no relative line.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private theorem above_first_mem_pivotComplement (a : Fin p → Fin n) (ha : StrictAnti a)
    (z : Fin p) (hz : z.val = 0) (r : Fin n) (hr : a z < r) :
    r ∈ (Finset.univ.image a)ᶜ := by
  apply Finset.mem_compl.mpr
  intro h
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
  have hzi : z ≤ i := show z.val ≤ i.val from by omega
  rw [← he] at hr
  exact (not_lt_of_ge (ha.antitone hzi)) hr

/-- Before saturation, the omitted window in the original pivot
complement consists of the ambient interval of precisely that size. -/
theorem mem_pieriOmittedRows_pivotComplement_iff_of_fit
    (a : Fin p → Fin n) (ha : StrictAnti a) (z : Fin p) (hz : z.val = 0)
    (q : ℕ) (hq : q ≤ ((Finset.univ.image a)ᶜ).card) (hFit : q ≤ n-1-(a z).val) (r : Fin n) :
    let S := (Finset.univ.image a)ᶜ
    let O := pieriOmittedRows S (pieriCoordinateCut S ((a z).val+1)) q hq
    r ∈ O ↔ a z < r ∧ r.val ≤ (a z).val+O.card := by
  dsimp only
  rw [card_pieriOmittedRows]
  exact mem_pieriOmittedRows_iff_of_fit _ _ (above_first_mem_pivotComplement a ha z hz) q hq hFit r

theorem pieriHardFirstWord_fits_of_unsaturatedWindow (a b : Fin p → Fin n) (z : Fin p) (hHead : b z = a z)
    (q : ℕ) (hq : q ≤ ((Finset.univ.image a)ᶜ).card) (hFit : q < n-1-(a z).val) :
    let S := (Finset.univ.image a)ᶜ
    let O := pieriOmittedRows S (pieriCoordinateCut S ((a z).val+1)) q hq
    (b z).val+O.card+1 < n := by
  dsimp only
  rw [card_pieriOmittedRows, hHead]
  omega

/-- The saturated omitted window contains every row above the greatest
original pivot. -/
theorem mem_pieriOmittedRows_pivotComplement_of_sat
    (a : Fin p → Fin n) (ha : StrictAnti a) (z : Fin p) (hz : z.val = 0)
    (q : ℕ) (hq : q ≤ ((Finset.univ.image a)ᶜ).card) (hSat : n-1-(a z).val ≤ q)
    (r : Fin n) (hr : a z < r) :
    let S := (Finset.univ.image a)ᶜ
    r ∈ pieriOmittedRows S (pieriCoordinateCut S ((a z).val+1)) q hq := by
  let S := (Finset.univ.image a)ᶜ
  let j := pieriCoordinateCut S ((a z).val+1)
  have hAbove := above_first_mem_pivotComplement a ha z hz
  have hrS : r ∈ S := hAbove r hr
  have hrRange : r ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hrS
  obtain ⟨i,hi⟩ := hrRange
  have hCut : j ≤ i.val := by
    have hLe : (a z).val+1 ≤ r.val := Nat.succ_le_of_lt hr
    have hMono := monotone_pieriCoordinateCut S hLe
    have hCard : pieriCoordinateCut S ((S.orderEmbOfFin rfl) i).val = i.val :=
      card_filter_lt_position S i
    rw [← hi, hCard] at hMono
    exact hMono
  have hSplit := pieriCoordinateCut_add_card_above_eq S (a z) hAbove
  change j + (n-1-(a z).val) = S.card at hSplit
  have hWindow : S.card-q ≤ j := by omega
  change r ∈ pieriOmittedRows S j q hq
  rw [← hi, position_mem_pieriOmittedRows_iff, pieriOmittedStart, min_eq_right hWindow]
  omega

/-- The line cut in the first successor vanishes on the saturated
omitted window. -/
theorem pieriTail_inf_omittedPivotWindow_eq_bot_of_sat
    (a : Fin p → Fin n) (ha : StrictAnti a) (z : Fin p) (hz : z.val = 0)
    (q : ℕ) (hq : q ≤ ((Finset.univ.image a)ᶜ).card) (hSat : n-1-(a z).val ≤ q) :
    let S := (Finset.univ.image a)ᶜ
    let O := pieriOmittedRows S (pieriCoordinateCut S ((a z).val+1)) q hq
    pieriTail ℂ n ((a z).val+1) ⊓ flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ = ⊥ := by
  dsimp only
  apply le_antisymm _ bot_le
  intro v hv
  rw [Submodule.mem_bot]
  funext r
  change v r = 0
  by_cases hr : r.val < (a z).val+1
  · exact (mem_pieriTail ℂ).mp hv.1 r hr
  · have hAbove : a z < r := show (a z).val < r.val from by omega
    have hm := mem_pieriOmittedRows_pivotComplement_of_sat a ha z hz q hq hSat r hAbove
    exact (mem_flagCoordinateSubspace _ _).mp hv.2 r (Finset.notMem_compl.mpr (Finset.mem_union_right _ hm))

end QtSelection.LR.Horn
