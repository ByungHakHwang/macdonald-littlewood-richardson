import QtSelection.LR.Horn.Spectra.SchubertChevalleyFrameChart
import QtSelection.LR.Horn.Spectra.SchubertPieriIndexChain

/-!
# Adjacent head charts from successive Pieri words

Reversal sends the descending tail words of the Pieri pencil to the
increasing pivot rows of the Schubert head chart. A one-step successor
gives exactly the adjacent chart with the changed index as its pivot.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- The head positions corresponding to a decreasing tail word. -/
def pieriWordHeadPositions (b : Fin p → Fin n) : Finset (Fin n) :=
  Finset.univ.image fun i ↦ (b i).rev

theorem card_pieriWordHeadPositions (b : Fin p → Fin n) (hb : StrictAnti b) :
    (pieriWordHeadPositions b).card = p := by
  unfold pieriWordHeadPositions
  have h : Function.Injective (fun i ↦ (b i).rev) := Fin.rev_injective.comp hb.injective
  rw [Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]

theorem orderEmbOfFin_pieriWordHeadPositions (b : Fin p → Fin n) (hb : StrictAnti b)
    (h : (pieriWordHeadPositions b).card = p) :
    (pieriWordHeadPositions b).orderEmbOfFin h = (fun i ↦ (b i).rev) := by
  symm
  apply Finset.orderEmbOfFin_unique h
  · intro i
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · intro i k hik
    exact Fin.rev_lt_rev.mpr (hb hik)

/-- Two consecutive interlacing words give the matching adjacent head
pivot chart. -/
def schubertAdjacentPivot_of_pieriIncrement (a b c : Fin p → Fin n)
    (hb : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b))
    (hc : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ c))
    (k : Fin p) (hStep : Fin.val ∘ c = pieriIncrement (Fin.val ∘ b) k) :
    SchubertAdjacentPivot (pieriWordHeadPositions c) (pieriWordHeadPositions b) p := by
  have hb' : StrictAnti b := fun _ _ h ↦ hb.strictAnti h
  have hc' : StrictAnti c := fun _ _ h ↦ hc.strictAnti h
  let hB := card_pieriWordHeadPositions b hb'
  let hC := card_pieriWordHeadPositions c hc'
  have hBe := orderEmbOfFin_pieriWordHeadPositions b hb' hB
  have hCe := orderEmbOfFin_pieriWordHeadPositions c hc' hC
  refine ⟨hC,hB,k,?_,?_,?_⟩
  · have h := congrFun hStep k
    simp only [pieriIncrement, Function.comp_apply, ite_true] at h
    rw [show ((pieriWordHeadPositions b).orderEmbOfFin hB k) = (b k).rev from congrFun hBe k,
      show ((pieriWordHeadPositions c).orderEmbOfFin hC k) = (c k).rev from congrFun hCe k]
    simp only [Fin.val_rev]
    omega
  · intro i hi
    have h := congrFun hStep i
    simp only [pieriIncrement, Function.comp_apply, ite_eq_right hi, Nat.add_zero] at h
    rw [show ((pieriWordHeadPositions b).orderEmbOfFin hB i) = (b i).rev from congrFun hBe i,
      show ((pieriWordHeadPositions c).orderEmbOfFin hC i) = (c i).rev from congrFun hCe i]
    exact congrArg Fin.rev (Fin.ext h.symm)
  · intro i j hij
    rw [show ((pieriWordHeadPositions b).orderEmbOfFin hB i) = (b i).rev from congrFun hBe i,
      show ((pieriWordHeadPositions c).orderEmbOfFin hC j) = (c j).rev from congrFun hCe j]
    exact Fin.rev_lt_rev.mpr ((hc.2 i j hij).trans_le (hb.1 i))

@[simp] theorem schubertAdjacentPivot_of_pieriIncrement_pivot (a b c : Fin p → Fin n)
    (hb : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b))
    (hc : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ c))
    (k : Fin p) (hStep : Fin.val ∘ c = pieriIncrement (Fin.val ∘ b) k) :
    (schubertAdjacentPivot_of_pieriIncrement a b c hb hc k hStep).pivot = k := rfl

/-- The first changed position remains among the surviving coordinates of
the original complement. -/
theorem firstPieriChange_mem_original_complement (a b : Fin p → Fin n)
    (ha : StrictAnti a) (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b))
    {j : Fin p} (hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b) j) :
    b j ∈ (Finset.univ.image a)ᶜ := by
  apply Finset.mem_compl.mpr
  rintro h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  by_cases hij : i < j
  · exact (hInter.2 i j hij).ne (congrArg Fin.val hi).symm
  · exact (not_lt_of_ge (ha.antitone (le_of_not_gt hij))) (hi.symm ▸ hFirst.1)

end QtSelection.LR.Horn
