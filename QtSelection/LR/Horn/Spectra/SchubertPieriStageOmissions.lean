import QtSelection.LR.Horn.Spectra.SchubertPieriOmittedCut
import QtSelection.LR.Horn.Spectra.SchubertPieriStageSupport

/-!
# Canonical omitted rows along the Pieri stages

The omitted rows of a nonfirst branch obey the stationary counting
budget both before and after the first pivot reaches saturation. A
saturated branch whose changed pivot was omitted has an empty
stationary relative section.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev originalPivots (a : Fin p → Fin n) : Finset (Fin n) := Finset.univ.image a

private theorem card_pieriOriginalComplement (a : Fin p → Fin n) (ha : StrictAnti a) :
    ((originalPivots a)ᶜ).card = n-p := by
  rw [Finset.card_compl,Fintype.card_fin,Finset.card_image_of_injective _ ha.injective,
    Finset.card_univ,Fintype.card_fin]

private theorem above_originalPivot_mem_compl (a : Fin p → Fin n) (ha : StrictAnti a)
    (z : Fin p) (hz : z.val = 0) (r : Fin n) (hr : a z < r) : r ∈ (originalPivots a)ᶜ := by
  apply Finset.mem_compl.mpr
  intro h
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
  have hzi : z ≤ i := by change z.val ≤ i.val; omega
  exact hr.not_ge (he ▸ ha.antitone hzi)

/-- The omitted coordinates for a stage, with the greatest original
pivot as the starting point of its window. -/
def pieriStageOmissions (a : Fin p → Fin n) (ha : StrictAnti a) (z : Fin p)
    (q : ℕ) (hq : q ≤ n-p) : Finset (Fin n) :=
  pieriOmittedRows (originalPivots a)ᶜ
    (pieriCoordinateCut (originalPivots a)ᶜ ((a z).val+1)) q ((card_pieriOriginalComplement a ha).symm ▸ hq)

@[simp]
theorem card_pieriStageOmissions (a : Fin p → Fin n) (ha : StrictAnti a) (z : Fin p)
    (q : ℕ) (hq : q ≤ n-p) : (pieriStageOmissions a ha z q hq).card = q :=
  card_pieriOmittedRows _ _ _ _

theorem disjoint_pieriStageOmissions (a : Fin p → Fin n) (ha : StrictAnti a) (z : Fin p)
    (q : ℕ) (hq : q ≤ n-p) : Disjoint (originalPivots a) (pieriStageOmissions a ha z q hq) := by
  apply Finset.disjoint_left.mpr
  intro r hr ho
  have hC := pieriOmittedRows_subset _ _ _ _ ho
  exact (Finset.mem_compl.mp hC) hr

/-- Every additional omitted row is above a surviving leading row in
the dimension budget for a nonfirst change. -/
theorem stageOmissions_above_for_relativeBranch
    (a b : Fin p → Fin n) (ha : StrictAnti a) (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b))
    (z j : Fin p) (hz : z.val = 0) (hzj : z < j)
    (hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b) j)
    (q : ℕ) (hq : q ≤ n-p) (i : Fin p) (r : Fin n) (hir : b i ≤ r)
    (hR : r ∉ (originalPivots a) ∪ pieriStageOmissions a ha z q hq)
    (o : Fin n) (hO : o ∈ pieriStageOmissions a ha z q hq) : b i < o := by
  let S := (originalPivots a)ᶜ
  have hQ : q ≤ S.card := (card_pieriOriginalComplement a ha).symm ▸ hq
  have hAvail := above_originalPivot_mem_compl a ha z hz
  have hO' : o ∈ pieriOmittedRows S (pieriCoordinateCut S ((a z).val+1)) q hQ := hO
  by_cases hFit : q ≤ n-1-(a z).val
  · have hB : b z = a z := Fin.ext (hFirst.2 z hzj).symm
    have hzi : z ≤ i := by change z.val ≤ i.val; omega
    have hb : b i ≤ b z := hInter.strictAnti.antitone hzi
    rw [hB] at hb
    exact hb.trans_lt ((mem_pieriOmittedRows_iff_of_fit S (a z) hAvail q hQ hFit o).mp hO').1
  · have hSr : r ∈ S := Finset.mem_compl.mpr (fun h ↦ hR (Finset.mem_union.mpr (Or.inl h)))
    have hOr : r ∉ pieriStageOmissions a ha z q hq := fun h ↦ hR (Finset.mem_union.mpr (Or.inr h))
    have hr' : r ∈ S \ pieriOmittedRows S (pieriCoordinateCut S ((a z).val+1)) q hQ :=
      Finset.mem_sdiff.mpr ⟨hSr,hOr⟩
    exact hir.trans_lt (lt_of_mem_pieriOmittedRows_of_sat S (a z) hAvail q hQ (by omega) hr' hO')

/-- If a changed pivot is omitted in the saturated range, all
supported coordinates are strictly below it. -/
theorem stageSupported_lt_of_omitted_at_saturation
    (a : Fin p → Fin n) (ha : StrictAnti a) (z : Fin p) (hz : z.val = 0)
    (q : ℕ) (hq : q ≤ n-p) (hSat : n-1-(a z).val ≤ q)
    {r o : Fin n}
    (hr : r ∈ ((originalPivots a) ∪ pieriStageOmissions a ha z q hq)ᶜ)
    (ho : o ∈ pieriStageOmissions a ha z q hq) : r < o := by
  let S := (originalPivots a)ᶜ
  have hQ : q ≤ S.card := (card_pieriOriginalComplement a ha).symm ▸ hq
  have hAvail := above_originalPivot_mem_compl a ha z hz
  have hR := Finset.mem_compl.mp hr
  have hr' : r ∈ S \ pieriOmittedRows S (pieriCoordinateCut S ((a z).val+1)) q hQ :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr (fun h ↦ hR (Finset.mem_union.mpr (Or.inl h))),
      fun h ↦ hR (Finset.mem_union.mpr (Or.inr h))⟩
  exact lt_of_mem_pieriOmittedRows_of_sat S (a z) hAvail q hQ hSat hr' ho

end QtSelection.LR.Horn
