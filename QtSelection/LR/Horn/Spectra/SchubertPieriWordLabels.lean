import QtSelection.LR.Horn.Spectra.SchubertPieriBranchIndexing
import QtSelection.LR.Horn.Spectra.SchubertPieriCoverCounts
import QtSelection.LR.Horn.Spectra.SchubertPieriAdjacentLabels
import QtSelection.LR.Horn.Spectra.SchubertMaxRowCombinatorics

/-!
# The diagram labels of bounded Pieri words

Reversing each of the dual head slots gives a decreasing word. Its
excess over the original word is exactly the horizontal strip size.
-/

noncomputable section

open TauCeti QtSelection.LR

namespace QtSelection.LR.Horn

variable {n p d : ℕ}

private abbrev HeadSlots (hp : p ≤ n) (B : SchubertLabel n p) :=
  schubertLabelSlots hp (schubertLabelDual hp B)

/-- The decreasing Sottile word of a rectangular input label. -/
def schubertPieriWord (hp : p ≤ n) (B : SchubertLabel n p) (i : Fin p) : Fin n :=
  ((HeadSlots hp B).orderEmbOfFin (card_schubertLabelSlots hp _) i).rev

theorem strictAnti_schubertPieriWord (hp : p ≤ n) (B : SchubertLabel n p) :
    StrictAnti (schubertPieriWord hp B) := by
  intro i j hij
  exact Fin.rev_lt_rev.mpr (((HeadSlots hp B).orderEmbOfFin (card_schubertLabelSlots hp _)).strictMono hij)

@[simp] theorem pieriWordHeadPositions_schubertPieriWord (hp : p ≤ n) (B : SchubertLabel n p) :
    pieriWordHeadPositions (schubertPieriWord hp B) = HeadSlots hp B := by
  simp [pieriWordHeadPositions, schubertPieriWord, Finset.image_orderEmbOfFin_univ]

theorem schubertPieriWord_val (hp : p ≤ n) (B : SchubertLabel n p) (i : Fin p) :
    (schubertPieriWord hp B i).val = B.val.rowLen i.val + i.rev.val := by
  have hRow := (B.val.rowLen_anti 0 i.val i.val.zero_le).trans B.property.2
  have hi := i.isLt
  unfold schubertPieriWord
  rw [Fin.val_rev,schubertLabelSlots_dual_orderEmb_val,Fin.val_rev]
  omega

private theorem sum_schubertPieriWord (hp : p ≤ n) (B : SchubertLabel n p) :
    (∑ i : Fin p, (schubertPieriWord hp B i).val) = B.val.card + ∑ i : Fin p, i.rev.val := by
  simp_rw [schubertPieriWord_val]
  rw [Finset.sum_add_distrib, YoungDiagram.card_eq_sum_range_rowLen _ B.property.1,
    Fin.sum_univ_eq_sum_range]

/-- Horizontal diagram covers and the bounded word interlacings
describe the same inequalities on their positions. -/
theorem pieriInterlacing_schubertPieriWord_iff (hp : p ≤ n) (B M : SchubertLabel n p) :
    PieriInterlacing (Fin.val ∘ schubertPieriWord hp B) (Fin.val ∘ schubertPieriWord hp M) ↔
      HorizontalStrip B.val M.val := by
  rw [horizontalStrip_iff_interlacedBy, YoungDiagram.interlacedBy_iff]
  unfold PieriInterlacing
  simp only [Function.comp_apply, schubertPieriWord_val]
  constructor
  · rintro ⟨hLe,hSep⟩ i
    by_cases hi : i < p
    · let a : Fin p := ⟨i,hi⟩
      have h₂ := hLe a
      change B.val.rowLen i + a.rev.val ≤ M.val.rowLen i + a.rev.val at h₂
      refine ⟨?_,Nat.le_of_add_le_add_right h₂⟩
      by_cases hj : i+1 < p
      · let b : Fin p := ⟨i+1,hj⟩
        have hs := hSep a b (show a < b from Nat.lt_succ_self i)
        change M.val.rowLen (i+1) + b.rev.val < B.val.rowLen i + a.rev.val at hs
        have hr : a.rev.val = b.rev.val + 1 := by simp [Fin.val_rev,a,b]; omega
        omega
      · have hz : M.val.rowLen (i+1) = 0 :=
          YoungDiagram.rowLen_eq_zero_of_colLen_le (M.property.1.trans (Nat.le_of_not_gt hj))
        rw [hz]
        exact Nat.zero_le _
    · have hB : B.val.rowLen i = 0 :=
        YoungDiagram.rowLen_eq_zero_of_colLen_le (B.property.1.trans (Nat.le_of_not_gt hi))
      have hM : M.val.rowLen i = 0 :=
        YoungDiagram.rowLen_eq_zero_of_colLen_le (M.property.1.trans (Nat.le_of_not_gt hi))
      have hM' : M.val.rowLen (i+1) = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le
        (M.property.1.trans ((Nat.le_of_not_gt hi).trans (Nat.le_succ i)))
      simp [hB,hM,hM']
  · intro h
    refine ⟨fun i ↦ Nat.add_le_add_right (h i.val).2 _, fun i j hij ↦ ?_⟩
    have hRow := (M.val.rowLen_anti (i.val+1) j.val (Nat.succ_le_of_lt hij)).trans (h i.val).1
    have hRev : j.rev.val < i.rev.val := Fin.rev_lt_rev.mpr hij
    omega

/-- The label of a decreasing word, with its reversed head slots. -/
def schubertLabelOfPieriWord (hp : p ≤ n) (b : Fin p → Fin n) (hb : StrictAnti b) : SchubertLabel n p :=
  schubertLabelDual hp (piRectangleEquiv hp ⟨pieriWordHeadPositions b, card_pieriWordHeadPositions b hb⟩)

@[simp] theorem headSlots_schubertLabelOfPieriWord (hp : p ≤ n) (b : Fin p → Fin n) (hb : StrictAnti b) :
    HeadSlots hp (schubertLabelOfPieriWord hp b hb) = pieriWordHeadPositions b := by
  unfold HeadSlots schubertLabelOfPieriWord
  rw [schubertLabelDual_dual]
  simp [schubertLabelSlots]

@[simp] theorem schubertPieriWord_schubertLabelOfPieriWord (hp : p ≤ n) (b : Fin p → Fin n) (hb : StrictAnti b) :
    schubertPieriWord hp (schubertLabelOfPieriWord hp b hb) = b := by
  let M := schubertLabelOfPieriWord hp b hb
  have h := Finset.orderEmbOfFin_unique (card_schubertLabelSlots hp (schubertLabelDual hp M))
    (f := fun i : Fin p ↦ (b i).rev)
    (fun i ↦ by
      change (b i).rev ∈ HeadSlots hp (schubertLabelOfPieriWord hp b hb)
      rw [headSlots_schubertLabelOfPieriWord]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    (fun _ _ hlt ↦ Fin.rev_lt_rev.mpr (hb hlt))
  funext i
  simpa only [schubertPieriWord, M, Fin.rev_rev] using (congrArg Fin.rev (congrFun h i)).symm

@[simp] theorem schubertLabelOfPieriWord_schubertPieriWord (hp : p ≤ n) (B : SchubertLabel n p) :
    schubertLabelOfPieriWord hp (schubertPieriWord hp B) (strictAnti_schubertPieriWord hp B) = B := by
  apply (show Function.Involutive (schubertLabelDual hp) from schubertLabelDual_dual hp).injective
  apply Subtype.ext
  rw [← pi_schubertLabelSlots hp (schubertLabelDual hp
    (schubertLabelOfPieriWord hp (schubertPieriWord hp B) (strictAnti_schubertPieriWord hp B))),
    ← pi_schubertLabelSlots hp (schubertLabelDual hp B)]
  exact congrArg pi ((headSlots_schubertLabelOfPieriWord _ _ _).trans
    (pieriWordHeadPositions_schubertPieriWord _ _))

/-- Bounded words of a fixed displacement correspond to the actual
rectangular horizontal covers of that degree. -/
def schubertPieriWordEquivHorizontalCover (hp : p ≤ n) (B : SchubertLabel n p) :
    BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n d ≃ SchubertHorizontalCover B d where
  toFun b := by
    have hb : StrictAnti b.val := fun _ _ h ↦ b.property.1.strictAnti h
    let M := schubertLabelOfPieriWord hp b.val hb
    have hM : schubertPieriWord hp M = b.val := schubertPieriWord_schubertLabelOfPieriWord hp b.val hb
    refine ⟨M, (pieriInterlacing_schubertPieriWord_iff hp B M).mp (hM.symm ▸ b.property.1), ?_⟩
    have he := b.property.2
    change (∑ i, (b.val i).val) = (∑ i, (schubertPieriWord hp B i).val) + d at he
    rw [← hM, sum_schubertPieriWord, sum_schubertPieriWord] at he
    change M.val.card = B.val.card + d
    omega
  invFun M := by
    refine ⟨schubertPieriWord hp M.val, (pieriInterlacing_schubertPieriWord_iff hp B M.val).mpr M.property.1, ?_⟩
    change (∑ i, (schubertPieriWord hp M.val i).val) = (∑ i, (schubertPieriWord hp B i).val) + d
    rw [sum_schubertPieriWord, sum_schubertPieriWord, M.property.2, Nat.add_right_comm]
  left_inv b := by
    apply Subtype.ext
    exact schubertPieriWord_schubertLabelOfPieriWord hp b.val (fun _ _ h ↦ b.property.1.strictAnti h)
  right_inv M := by
    apply Subtype.ext
    apply schubertLabelOfPieriWord_schubertPieriWord

@[simp] theorem headSlots_schubertPieriWordEquivHorizontalCover (hp : p ≤ n) (B : SchubertLabel n p)
    (b : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n d) :
    HeadSlots hp (schubertPieriWordEquivHorizontalCover hp B b).val = pieriWordHeadPositions b.val := by
  exact headSlots_schubertLabelOfPieriWord hp b.val (fun _ _ h ↦ b.property.1.strictAnti h)

end QtSelection.LR.Horn
