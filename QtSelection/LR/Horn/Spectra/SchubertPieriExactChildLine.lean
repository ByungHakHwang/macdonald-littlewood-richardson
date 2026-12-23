import QtSelection.LR.Horn.Spectra.SchubertPieriTerminalTruncation

/-!
# The relative line of an exact Pieri successor

On an exact child cell its first changed column generates the
relative intersection with the original pivot complement. At an
intermediate stage the extra omitted rows cut out explicit coordinates
of that same normalized column.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- The child relative incidence at exact pivots is the vanishing of
the additional rows of its first changed column. -/
theorem pieriExactChildMeet_iff_additionalColumnEntries_zero
    (a c : Fin p → Fin n) (ha : StrictAnti a) (hc : StrictAnti c) (k : Fin p)
    (hBefore : ∀ i < k, c i = a i) (hShift : a k < c k)
    (O : Finset (Fin n)) (B : Matrix (Fin n) (Fin p) ℂ)
    (hNorm : B.submatrix (fun i ↦ (c i).rev) id = 1)
    (hSupp : ∀ i r, (c i).rev < r → B r i = 0) :
    ((B.mulVecLin.range.map (pieriReverseRead n)) ⊓ pieriTail ℂ n (c k).val) ⊓
        flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ ≠ ⊥ ↔
      ∀ r ∈ O, B r.rev k = 0 := by
  let S := ((Finset.univ.image a) ∪ O)ᶜ
  let f : (Fin p → ℂ) →ₗ[ℂ] (Fin n → ℂ) := (pieriReverseRead n).comp B.mulVecLin
  have hRead (v : Fin p → ℂ) (i : Fin p) : f v (c i) = v i :=
    normalized_matrix_mulVec_read (fun i ↦ (c i).rev) B hNorm v i
  have hSingle (z : ℂ) (r : Fin n) : f (Pi.single k z) r = B r.rev k * z := by
    change (B *ᵥ Pi.single k z) r.rev = _
    rw [Matrix.mulVec_single]
    rfl
  have hUnit (i : Fin p) : f (Pi.single k 1) (c i) = (Pi.single k 1 : Fin p → ℂ) i := hRead _ i
  have hAbove (r : Fin n) (hr : r < c k) : B r.rev k = 0 :=
    hSupp k r.rev (Fin.rev_lt_rev.mpr hr)
  change _ ⊓ flagCoordinateSubspace S ≠ ⊥ ↔ _
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x,⟨⟨⟨y,⟨v,hy⟩,rfl⟩,hTail⟩,hSupport⟩,hne⟩
    subst y
    change f v ∈ pieriTail ℂ n (c k).val at hTail
    change f v ∈ flagCoordinateSubspace S at hSupport
    change f v ≠ 0 at hne
    have hOther (i : Fin p) (hi : i ≠ k) : v i = 0 := by
      rw [← hRead v i]
      rcases lt_or_gt_of_ne hi with hil | hir
      · have his : c i ∉ S := by
          rw [hBefore i hil]
          exact fun h ↦ Finset.mem_compl.mp h
            (Finset.mem_union_left O (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
        exact (mem_flagCoordinateSubspace S _).mp hSupport (c i) his
      · exact (mem_pieriTail ℂ).mp hTail (c i) (hc hir)
    have hV : v = Pi.single k (v k) := by
      funext i
      by_cases hi : i = k
      · subst i
        rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hi, hOther i hi]
    have hCoeff : v k ≠ 0 := by
      intro h
      apply hne
      rw [hV,h,Pi.single_zero,map_zero]
    intro r hr
    have hz := (mem_flagCoordinateSubspace S _).mp hSupport r
      (fun h ↦ Finset.mem_compl.mp h (Finset.mem_union_right _ hr))
    rw [hV,hSingle] at hz
    exact (mul_eq_zero.mp hz).resolve_right hCoeff
  · intro hO
    let v := (Pi.single k 1 : Fin p → ℂ)
    have hv (r : Fin n) : f v r = B r.rev k := (hSingle 1 r).trans (mul_one _)
    refine ⟨f v, ⟨⟨⟨B.mulVecLin v,LinearMap.mem_range_self B.mulVecLin v,rfl⟩,?_⟩,?_⟩,?_⟩
    · apply (mem_pieriTail ℂ).mpr
      intro r hr
      rw [hv]
      exact hAbove r hr
    · apply (mem_flagCoordinateSubspace S _).mpr
      intro r hr
      rcases Finset.mem_union.mp (Finset.notMem_compl.mp hr) with hP | h'
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hP
        by_cases hi : i < k
        · rw [← hBefore i hi,hUnit]
          simp [hi.ne]
        · rw [hv]
          exact hAbove (a i) ((ha.antitone (le_of_not_gt hi)).trans_lt hShift)
      · exact (hv r).trans (hO r h')
    · intro h
      have hZero := congrFun h (c k)
      rw [hUnit,Pi.single_eq_same,Pi.zero_apply] at hZero
      exact one_ne_zero hZero

end QtSelection.LR.Horn
