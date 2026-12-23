import QtSelection.LR.Horn.Spectra.GeometricHornRowCoordinates
import QtSelection.LR.Horn.Spectra.SchubertPairFramesGlobalization

/-!
# The row Pieri case of the top-degree Schubert comparison

The row test is equivalent to the horizontal-strip condition at matching
opposite coordinates. Existence at those coordinates for every third
frame supplies the universal incidence by the open frame transfer.
-/

noncomputable section

namespace QtSelection.LR.Horn

/-- At top degree a one-row input satisfies the geometric Horn condition
exactly when its tableau LR coefficient is positive. -/
theorem geometricHornIndices_iff_coefficient_pos_of_pi_eq_rowShape_right
    {n d : ℕ} {I J K : Finset (Fin n)} (hI : I.card = K.card) (hJ : J.card = K.card)
    (hp : 0 < K.card) (hProper : K.card < n) (hRow : pi J = rowShape d)
    (hDegree : (pi K).card = (pi I).card + d) :
    GeometricHornIndices I J K ↔ 0 < coefficient (pi I) (pi J) (pi K) := by
  classical
  constructor
  · exact fun h ↦ coefficient_pos_of_geometricHornIndices_of_pi_row h hRow hDegree
  · intro h
    have hStrip : HorizontalStrip (pi I) (pi K) := by
      by_contra hNo
      rw [hRow, coefficient_rowShape_eq_ite, ite_eq_right (fun hh ↦ hNo hh.1)] at h
      omega
    let p := K.card
    let q := n - p
    have hIc : Iᶜ.card = q := by simp only [Finset.card_compl, Fintype.card_fin, q, p, hI]
    have hJc : Jᶜ.card = q := by simp only [Finset.card_compl, Fintype.card_fin, q, p, hJ]
    have hKc : Kᶜ.card = q := by simp only [Finset.card_compl, Fintype.card_fin, q, p]
    let eA := orderedSplit I p q hI hIc
    let eB := orderedSplit J p q hJ hJc
    let eC := orderedSplit K p q rfl hKc
    have hA : StrictMono (fun i : Fin p ↦ eA (.inl i)) := strictMono_orderedSplit_inl I hI hIc
    have hB : StrictMono (fun i : Fin p ↦ eB (.inl i)) := strictMono_orderedSplit_inl J hJ hJc
    have hC : StrictMono (fun i : Fin p ↦ eC (.inl i)) := strictMono_orderedSplit_inl K rfl hKc
    have hConditions := (horizontalStrip_pi_iff_disjoint_intervals I K hI rfl).mp hStrip
    have hSum := sum_sub_of_pi_card_add I K hI rfl hConditions.1 hDegree
    refine ⟨p, q, eA, eB, eC, hp, Nat.sub_pos_of_lt hProper, hA, hB, hC,
      (selectedSpectralSlots_orderedSplit I hI hIc).symm,
      (selectedSpectralSlots_orderedSplit J hJ hJc).symm,
      (selectedSpectralSlots_orderedSplit K rfl hKc).symm, ?_⟩
    apply coordinateFlagIncidence_of_standard_head_tail eA eB eC
    intro B
    exact coordinateFlagIncidence_of_disjoint_row_intervals eA eB eC hp hA.monotone hC.monotone
      (row_slots_of_pi_eq_rowShape J hJ hRow) hConditions.1 hConditions.2 hSum B

end QtSelection.LR.Horn
