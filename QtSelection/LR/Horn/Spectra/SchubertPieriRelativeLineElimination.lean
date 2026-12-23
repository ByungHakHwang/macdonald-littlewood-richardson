import QtSelection.LR.Horn.Spectra.SchubertPieriTerminalTruncation

/-!
# Elimination of the relative line equations in a boundary cell

Normalize a nonzero relative line at its last nonzero coefficient.
The omitted pivot rows set earlier coefficients to zero, while every
other omitted row above the leading pivot solves one entry of the
leading normalized column.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private theorem mulVec_apply_eq_pivot_add_earlier
    (B : Matrix (Fin n) (Fin p) ℂ) (v : Fin p → ℂ) (i : Fin p)
    (hOne : v i = 1) (hZero : ∀ k, i < k → v k = 0) (r : Fin n) :
    (B *ᵥ v) r = B r i + ∑ k ∈ Finset.Iio i, B r k * v k := by
  rw [Matrix.mulVec, dotProduct]
  have hi : i ∈ (Finset.univ : Finset (Fin p)) := Finset.mem_univ i
  rw [← Finset.add_sum_erase _ _ hi, hOne, mul_one]
  congr 1
  symm
  have hSub : Finset.Iio i ⊆ Finset.univ.erase i :=
    fun k hk ↦ Finset.mem_erase.mpr ⟨(Finset.mem_Iio.mp hk).ne,Finset.mem_univ k⟩
  apply Finset.sum_subset hSub
  intro k hk hnot
  have hik : i < k := lt_of_le_of_ne
    (le_of_not_gt fun h ↦ hnot (Finset.mem_Iio.mpr h)) (Finset.mem_erase.mp hk).1.symm
  rw [hZero k hik,mul_zero]

private theorem reversed_mulVec_eq_zero_below_leading
    (c : Fin p → Fin n) (hc : StrictAnti c) (B : Matrix (Fin n) (Fin p) ℂ)
    (hSupp : ∀ j r, (c j).rev < r → B r j = 0) (v : Fin p → ℂ) (i : Fin p)
    (hZero : ∀ k, i < k → v k = 0) (r : Fin n) (hr : r < c i) :
    (pieriReverseRead n (B *ᵥ v)) r = 0 := by
  rw [pieriReverseRead_apply,Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : i < k
  · rw [hZero k hk,mul_zero]
  · have h : r < c k := hr.trans_le (hc.antitone (le_of_not_gt hk))
    rw [hSupp k r.rev (Fin.rev_lt_rev.mpr h),zero_mul]

/-- A relative line in an exact boundary cell is equivalent to
independent coefficient and free-entry equations in its leading
column. -/
theorem pieriRelativeMeet_iff_leadingColumnEquations
    (c : Fin p → Fin n) (hc : StrictAnti c) (L : ℕ) (S : Finset (Fin n))
    (B : Matrix (Fin n) (Fin p) ℂ)
    (hNorm : B.submatrix (fun i ↦ (c i).rev) id = 1)
    (hSupp : ∀ j r, (c j).rev < r → B r j = 0) :
    (B.mulVecLin.range.map (pieriReverseRead n) ⊓ pieriTail ℂ n L) ⊓ flagCoordinateSubspace Sᶜ ≠ ⊥ ↔
      ∃ i : Fin p, L ≤ (c i).val ∧ c i ∉ S ∧ ∃ v : Fin p → ℂ,
        v i = 1 ∧ (∀ k, i < k → v k = 0) ∧ (∀ k, c k ∈ S → v k = 0) ∧
        ∀ r ∈ S, c i < r → r ∉ Finset.univ.image c →
          B r.rev i = -(∑ k ∈ Finset.Iio i, B r.rev k * v k) := by
  classical
  let f : (Fin p → ℂ) →ₗ[ℂ] (Fin n → ℂ) := (pieriReverseRead n).comp B.mulVecLin
  have hRead (v : Fin p → ℂ) (i : Fin p) : f v (c i) = v i :=
    normalized_matrix_mulVec_read (fun i ↦ (c i).rev) B hNorm v i
  have hLine (v : Fin p → ℂ) (i : Fin p) (hOne : v i = 1) (hZero : ∀ k, i < k → v k = 0) (r : Fin n) :
      f v r = B r.rev i + ∑ k ∈ Finset.Iio i, B r.rev k * v k :=
    mulVec_apply_eq_pivot_add_earlier B v i hOne hZero r.rev
  have hSupport (v : Fin p → ℂ) :
      f v ∈ flagCoordinateSubspace Sᶜ ↔ ∀ r ∈ S, f v r = 0 := by
    rw [mem_flagCoordinateSubspace]
    simp only [Finset.notMem_compl]
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x,⟨⟨⟨y,⟨w,hy⟩,rfl⟩,hTail⟩,hM⟩,hne⟩
    subst y
    change f w ∈ pieriTail ℂ n L at hTail
    change f w ∈ flagCoordinateSubspace Sᶜ at hM
    change f w ≠ 0 at hne
    have hw : w ≠ 0 := fun h ↦ hne (h.symm ▸ f.map_zero)
    let T := Finset.univ.filter fun k : Fin p ↦ w k ≠ 0
    have hT : T.Nonempty := by
      by_contra hEmpty
      apply hw
      funext k
      by_contra h
      exact hEmpty ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    let i := T.max' hT
    have hi : w i ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem T hT)).2
    let v := (w i)⁻¹ • w
    have hOne : v i = 1 := by
      change (w i)⁻¹ * w i = 1
      exact inv_mul_cancel₀ hi
    have hLater (k : Fin p) (hik : i < k) : v k = 0 := by
      have hz : w k = 0 := by
        by_contra hn
        exact hik.not_ge (Finset.le_max' T k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
      change (w i)⁻¹ * w k = 0
      rw [hz,mul_zero]
    have hVtail : f v ∈ pieriTail ℂ n L := by
      change f ((w i)⁻¹ • w) ∈ _
      rw [map_smul]
      exact (pieriTail ℂ n L).smul_mem _ hTail
    have hVM : f v ∈ flagCoordinateSubspace Sᶜ := by
      change f ((w i)⁻¹ • w) ∈ _
      rw [map_smul]
      exact (flagCoordinateSubspace Sᶜ).smul_mem _ hM
    have hLead : f v (c i) = 1 := (hRead v i).trans hOne
    have hL : L ≤ (c i).val := le_of_not_gt fun hh ↦
      one_ne_zero (hLead.symm.trans ((mem_pieriTail ℂ).mp hVtail (c i) hh))
    have hSurvive : c i ∉ S := fun h ↦ one_ne_zero (hLead.symm.trans ((hSupport v).mp hVM _ h))
    refine ⟨i,hL,hSurvive,v,hOne,hLater,?_,?_⟩
    · intro k hk
      exact (hRead v k).symm.trans ((hSupport v).mp hVM _ hk)
    · intro r hr _ _
      have hr' := (hSupport v).mp hVM r hr
      rw [hLine v i hOne hLater r] at hr'
      exact eq_neg_of_add_eq_zero_left hr'
  · rintro ⟨i,hL,hI,v,hOne,hLater,hPiv,hFree⟩
    refine ⟨f v,⟨⟨⟨B.mulVecLin v,LinearMap.mem_range_self B.mulVecLin v,rfl⟩,?_⟩,?_⟩,?_⟩
    · apply (mem_pieriTail ℂ).mpr
      intro r hr
      exact reversed_mulVec_eq_zero_below_leading c hc B hSupp v i hLater r (hr.trans_le hL)
    · apply (hSupport v).mpr
      intro r hr
      rcases lt_trichotomy r (c i) with h | rfl | h
      · exact reversed_mulVec_eq_zero_below_leading c hc B hSupp v i hLater r h
      · exact (hI hr).elim
      · by_cases hPivot : r ∈ Finset.univ.image c
        · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hPivot
          exact (hRead v k).trans (hPiv k hr)
        · rw [hLine v i hOne hLater r,hFree r hr h hPivot,neg_add_cancel]
    · intro h
      have hi := congrFun h (c i)
      rw [hRead,hOne,Pi.zero_apply] at hi
      exact one_ne_zero hi

end QtSelection.LR.Horn
