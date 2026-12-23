import QtSelection.LR.Horn.Spectra.SchubertPieriTerminalTruncation

/-!
# The relative pencil with additional omitted rows

The square prefix read imposes the original pivot equations and the
normalized pencil equation. At an intermediate stage the remaining
omitted coordinate rows give additional linear constraints on that
square system's kernel line.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private theorem stageSupported_iff_earlier_pivots (a b : Fin p → Fin n)
    (ha : StrictAnti a) (j : Fin p) (hBefore : ∀ i < j, b i = a i) (hShift : a j < b j)
    (O : Finset (Fin n)) (x : Fin n → ℂ) (hx : x ∈ pieriTail ℂ n (b j).val) :
    x ∈ flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ ↔
      (∀ i < j, x (b i) = 0) ∧ ∀ r ∈ O, x r = 0 := by
  rw [mem_flagCoordinateSubspace]
  simp only [Finset.notMem_compl]
  constructor
  · intro h
    exact ⟨fun i hi ↦ by
      rw [hBefore i hi]
      exact h _ (Finset.mem_union_left O (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)),
      fun r hr ↦ h _ (Finset.mem_union_right _ hr)⟩
  · rintro ⟨hBeforeZero,hO⟩ r hr
    rcases Finset.mem_union.mp hr with hP | hO'
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hP
      by_cases hi : i < j
      · rw [← hBefore i hi]
        exact hBeforeZero i hi
      · exact (mem_pieriTail ℂ).mp hx (a i) ((ha.antitone (le_of_not_gt hi)).trans_lt hShift)
    · exact hO r hO'

private theorem terminalPrefixRead_iff_earlier_pivots (S : Finset (Fin n))
    (b : Fin p → Fin n) (j : Fin p) (l : ℕ) (u : ℂ) (x : Fin n → ℂ) :
    pieriTerminalSectionRead S (b ∘ pieriTerminalPrefix j) (Fin.last j.val) l u x = 0 ↔
      (∀ i < j, x (b i) = 0) ∧
        pieriPencilCovector ℂ (pieriCoordinateCut S (b j).val) l u 1 (pieriCoordinateRead S x) = 0 := by
  let k := pieriTerminalPrefix j
  let j' := Fin.last j.val
  have hj : k j' = j := pieriTerminalPrefix_last j
  change pieriTerminalSectionRead S (b ∘ k) j' l u x = 0 ↔ _
  constructor
  · intro h
    have hLast := congrFun h j'
    rw [pieriTerminalSectionRead_apply, ite_eq_left rfl, Function.comp_apply, hj, Pi.zero_apply] at hLast
    refine ⟨fun i hi ↦ ?_, hLast⟩
    let i' : Fin (j.val+1) := ⟨i.val, Nat.lt_succ_of_lt hi⟩
    have hne : i' ≠ j' := fun h' ↦ hi.ne (Fin.ext (congrArg (fun r : Fin (j.val+1) ↦ r.val) h'))
    have hki : k i' = i := Fin.ext rfl
    have he := congrFun h i'
    rw [pieriTerminalSectionRead_apply, ite_eq_right hne, Function.comp_apply, hki, Pi.zero_apply] at he
    exact he
  · rintro ⟨hBefore,hCov⟩
    funext i
    rw [pieriTerminalSectionRead_apply]
    by_cases hi : i = j'
    · subst i
      simpa only [ite_true, Function.comp_apply, hj, Pi.zero_apply] using hCov
    · have hiLT : k i < j := Fin.lt_def.mpr (by
        have hNe : i.val ≠ j.val := fun h ↦ hi (Fin.ext h)
        have hBound := i.isLt
        change i.val < j.val
        omega)
      simpa only [ite_eq_right hi, Function.comp_apply, Pi.zero_apply] using hBefore (k i) hiLT

/-- The intermediate normalized pencil has the square prefix kernel
and the extra omitted-coordinate equations on its line. -/
theorem mem_coordinatePieriSection_iff_stageRead_eq_zero
    (a b : Fin p → Fin n) (ha : StrictAnti a) (j : Fin p)
    (hBefore : ∀ i < j, b i = a i) (hShift : a j < b j)
    (O : Finset (Fin n)) (l : ℕ) (u : ℂ) (x : Fin n → ℂ)
    (hx : x ∈ pieriTail ℂ n (b j).val) :
    let S := ((Finset.univ.image a) ∪ O)ᶜ
    x ∈ coordinatePieriSection S (pieriCoordinateCut S (b j).val) l u ↔
      pieriTerminalSectionRead S (b ∘ pieriTerminalPrefix j) (Fin.last j.val) l u x = 0 ∧
        ∀ r ∈ O, x r = 0 := by
  dsimp only
  let S := ((Finset.univ.image a) ∪ O)ᶜ
  have hSupported : x ∈ coordinatePieriSection S (pieriCoordinateCut S (b j).val) l u ↔
      x ∈ flagCoordinateSubspace S ∧
      pieriPencilCovector ℂ (pieriCoordinateCut S (b j).val) l u 1 (pieriCoordinateRead S x) = 0 := by
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.property,hv.2⟩
    · rintro ⟨hS,hCov⟩
      let v : flagCoordinateSubspace S := ⟨x,hS⟩
      have hTail : v ∈ (pieriTail ℂ S.card (pieriCoordinateCut S (b j).val)).comap
          (pieriCoordinateFrame S).toLinearMap := by
        rw [← comap_pieriTail_eq_restricted_coordinate_cut]
        exact hx
      exact ⟨v,⟨hTail,hCov⟩,rfl⟩
  rw [hSupported, stageSupported_iff_earlier_pivots a b ha j hBefore hShift O x hx,
    terminalPrefixRead_iff_earlier_pivots S b j l u x]
  exact ⟨fun h ↦ ⟨⟨h.1.1,h.2⟩,h.1.2⟩, fun h ↦ ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

end QtSelection.LR.Horn
