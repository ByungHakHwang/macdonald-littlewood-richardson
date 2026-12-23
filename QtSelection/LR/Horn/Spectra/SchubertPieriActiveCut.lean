import QtSelection.LR.Horn.Spectra.SchubertPieriStageOmissions
import QtSelection.LR.Horn.Spectra.SchubertPieriAdjacentLabels

/-!
# Active cuts of consecutive Pieri stages

When the changed pivot survives in the stationary branch, its cut
uses the normalized special member. When it is omitted in the
saturated range, the entire earlier support lies at or below that
pivot and all the proposed successor relative tails vanish.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev originalPivots (a : Fin p → Fin n) : Finset (Fin n) := Finset.univ.image a

/-- The surviving coordinates for a Pieri stage. -/
abbrev pieriStageSupportRows (a : Fin p → Fin n) (ha : StrictAnti a) (z : Fin p)
    (q : ℕ) (hq : q ≤ n-p) :=
  ((originalPivots a) ∪ pieriStageOmissions a ha z q hq)ᶜ

private theorem stageSupport_eq_sdiff (a : Fin p → Fin n) (O : Finset (Fin n)) :
    ((originalPivots a) ∪ O)ᶜ = (originalPivots a)ᶜ \ O := by
  ext r
  simp only [Finset.mem_sdiff,Finset.mem_compl,Finset.mem_union,not_or]

private theorem originalComplement_card (a : Fin p → Fin n) (ha : StrictAnti a) :
    ((originalPivots a)ᶜ).card = n-p := by
  rw [Finset.card_compl,Fintype.card_fin,Finset.card_image_of_injective _ ha.injective,
    Finset.card_univ,Fintype.card_fin]

private theorem above_firstPivot_mem_compl (a : Fin p → Fin n) (ha : StrictAnti a)
    (z : Fin p) (hz : z.val = 0) (r : Fin n) (hr : a z < r) : r ∈ (originalPivots a)ᶜ := by
  apply Finset.mem_compl.mpr
  intro h
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
  have hzi : z ≤ i := by change z.val ≤ i.val; omega
  exact hr.not_ge (he ▸ ha.antitone hzi)

private theorem survives_fitting_omittedRows (a b : Fin p → Fin n)
    (ha : StrictAnti a) (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b))
    (z j : Fin p) (hz : z.val = 0) (hzj : z < j)
    (hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b) j)
    (q : ℕ) (hq : q ≤ n-p) (hFit : q ≤ n-1-(a z).val) :
    b j ∈ pieriStageSupportRows a ha z q hq := by
  have hB : b z = a z := Fin.ext (hFirst.2 z hzj).symm
  have hLt : b j < a z := hB ▸ hInter.strictAnti hzj
  have hC := firstPieriChange_mem_original_complement a b ha hInter hFirst
  apply Finset.mem_compl.mpr
  rintro h
  rcases Finset.mem_union.mp h with hA | hO
  · exact Finset.mem_compl.mp hC hA
  · let S := (originalPivots a)ᶜ
    have hQ : q ≤ S.card := (originalComplement_card a ha).symm ▸ hq
    exact hLt.not_gt ((mem_pieriOmittedRows_iff_of_fit S (a z) (above_firstPivot_mem_compl a ha z hz)
      q hQ hFit (b j)).mp hO).1

/-- Successive canonical omitted stages identify the actual deleted
coordinate and distinguish the active and identically empty cuts. -/
theorem exists_pieriStageActiveCut (a b : Fin p → Fin n)
    (ha : StrictAnti a) (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b))
    (z j : Fin p) (hz : z.val = 0) (hzj : z < j)
    (hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b) j)
    (q : ℕ) (hq : q+1 ≤ n-p) :
    let U := pieriStageSupportRows a ha z q (q.le_succ.trans hq)
    let V := pieriStageSupportRows a ha z (q+1) hq
    ∃ k : Fin U.card, V = U.erase (position U k) ∧
      (b j ∈ V → b j ∈ U ∧ pieriCoordinateCut U (b j).val < k.val+1) ∧
      (b j ∉ V → ∀ r ∈ U, r ≤ b j) := by
  let S := (originalPivots a)ᶜ
  let U := pieriStageSupportRows a ha z q (q.le_succ.trans hq)
  let V := pieriStageSupportRows a ha z (q+1) hq
  have hQ : q+1 ≤ S.card := (originalComplement_card a ha).symm ▸ hq
  have hAvail := above_firstPivot_mem_compl a ha z hz
  have hU : U = S \ pieriOmittedRows S (pieriCoordinateCut S ((a z).val+1)) q (q.le_succ.trans hQ) :=
    stageSupport_eq_sdiff a _
  have hV : V = S \ pieriOmittedRows S (pieriCoordinateCut S ((a z).val+1)) (q+1) hQ :=
    stageSupport_eq_sdiff a _
  have hStep : ∃ k : Fin U.card, V = U.erase (position U k) ∧
      (q+1 ≤ n-1-(a z).val → (position U k).val = (a z).val+q+1) ∧
      (n-1-(a z).val ≤ q+1 → ∀ x ∈ V, x < position U k) ∧
      (∀ x : Fin n, x ≤ position U k → pieriCoordinateCut U x.val < k.val+1) := by
    rw [hU,hV]
    exact exists_pieriOmittedStep S (a z) hAvail q hQ
  obtain ⟨k,hErase,hFitDrop,hSatDrop,hCut⟩ := hStep
  refine ⟨k,hErase,?_,?_⟩
  · intro hb
    have hbE : b j ∈ U.erase (position U k) := by rw [← hErase]; exact hb
    have hbU := Finset.mem_of_mem_erase hbE
    have hbDrop : b j ≤ position U k := by
      by_cases hFit : q+1 ≤ n-1-(a z).val
      · have hB : b z = a z := Fin.ext (hFirst.2 z hzj).symm
        have hLt : (b j).val < (a z).val := hB ▸ hInter.strictAnti hzj
        have hDrop := hFitDrop hFit
        change (b j).val ≤ (position U k).val
        omega
      · exact (hSatDrop (by omega) (b j) hb).le
    exact ⟨hbU,hCut _ hbDrop⟩
  · intro hb r hr
    have hNoFit : ¬ q+1 ≤ n-1-(a z).val := fun hF ↦
      hb (survives_fitting_omittedRows a b ha hInter z j hz hzj hFirst (q+1) hq hF)
    have hDropLe : position U k ≤ b j := by
      by_cases hBinU : b j ∈ U
      · by_contra hLe
        have hNe : b j ≠ position U k := (lt_of_not_ge hLe).ne
        apply hb
        change b j ∈ V
        rw [hErase]
        exact Finset.mem_erase.mpr ⟨hNe,hBinU⟩
      · have hC := firstPieriChange_mem_original_complement a b ha hInter hFirst
        have hO : b j ∈ pieriStageOmissions a ha z q (q.le_succ.trans hq) := by
          by_contra hO
          apply hBinU
          apply Finset.mem_compl.mpr
          intro h
          exact (Finset.mem_union.mp h).elim (Finset.mem_compl.mp hC) hO
        exact (stageSupported_lt_of_omitted_at_saturation a ha z hz q (q.le_succ.trans hq) (by omega)
          (position_mem _ _) hO).le
    by_cases hrEq : r = position U k
    · exact hrEq.symm ▸ hDropLe
    · have hrV : r ∈ V := by rw [hErase]; exact Finset.mem_erase.mpr ⟨hrEq,hr⟩
      exact (hSatDrop (by omega) r hrV).le.trans hDropLe

end QtSelection.LR.Horn
