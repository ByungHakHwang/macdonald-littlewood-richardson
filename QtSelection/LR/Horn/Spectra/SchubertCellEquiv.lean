import QtSelection.LR.Horn.Spectra.SchubertCellCoordinates
import QtSelection.LR.Horn.Spectra.SchubertOrderedSplit

/-!
# Free coordinates of a Schubert cell

A normalized echelon matrix represents a unique plane. Inverse pivot
restriction recovers the matrix and its free entries from that plane.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Vectors (n : ℕ) := Fin n → ℂ

variable {n : ℕ}

/-- Planes with exactly the given positions relative to the head flag. -/
def CoordinateSchubertCell (S : Finset (Fin n)) : Type :=
  {W : Submodule ℂ (Vectors n) // flagPosition W (coordinateHead n) = S}

private def schubertPivotVector {S : Finset (Fin n)} (W : CoordinateSchubertCell S) (i : S) : W.val :=
  (pivotRestrictionEquiv W.val S W.property).symm (Pi.single i 1)

private theorem schubertPivotVector_pivot {S : Finset (Fin n)} (W : CoordinateSchubertCell S)
    (i j : S) : (schubertPivotVector W i).val j.val = (Pi.single i 1 : S → ℂ) j :=
  congrFun ((pivotRestrictionEquiv W.val S W.property).apply_symm_apply (Pi.single i 1)) j

private def cellFreeCoordinates {S : Finset (Fin n)} (W : CoordinateSchubertCell S) (a : SchubertFreeEntry S) : ℂ :=
  (schubertPivotVector W a.val.2).val a.val.1

private theorem schubertCellMatrix_eq_pivotVector {S : Finset (Fin n)} (W : CoordinateSchubertCell S)
    (i : S) (j : Fin n) : schubertCellMatrix S (cellFreeCoordinates W) j i = (schubertPivotVector W i).val j := by
  by_cases h : j ∈ S
  · let k : S := ⟨j, h⟩
    change schubertCellMatrix S (cellFreeCoordinates W) k.val i = (schubertPivotVector W i).val k.val
    rw [schubertCellMatrix_pivot, schubertPivotVector_pivot]
  · by_cases hl : j < i.val
    · exact schubertCellMatrix_free S (cellFreeCoordinates W) ⟨(j, i), h, hl⟩
    · have hu : i.val < j := lt_of_le_of_ne (le_of_not_gt hl) (fun he ↦ h (he ▸ i.property))
      rw [schubertCellMatrix_above S _ i j hu]
      exact (pivotRestrictionEquiv_symm_single_above_eq_zero W.val S W.property i hu).symm

private theorem range_schubertCellMatrix_cellFreeCoordinates {S : Finset (Fin n)}
    (W : CoordinateSchubertCell S) : (schubertCellMatrix S (cellFreeCoordinates W)).mulVecLin.range = W.val := by
  let B := schubertCellMatrix S (cellFreeCoordinates W)
  apply Submodule.eq_of_le_of_finrank_le
  · intro v hv
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hv
    have h : B.mulVecLin x = ∑ i : S, x i • (schubertPivotVector W i).val := by
      funext j
      change (B *ᵥ x) j = _
      rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      change schubertCellMatrix S (cellFreeCoordinates W) j i * x i = x i * (schubertPivotVector W i).val j
      rw [schubertCellMatrix_eq_pivotVector W i j, mul_comm]
    rw [h]
    exact Submodule.sum_mem _ (fun i _ ↦ W.val.smul_mem _ (schubertPivotVector W i).property)
  · rw [LinearMap.finrank_range_of_inj (injective_schubertCellMatrix_mulVecLin S (cellFreeCoordinates W)),
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have h := card_flagPosition W.val (coordinateHead n) (Module.finrank_fin_fun ℂ)
      (monotone_coordinateHead n) finrank_coordinateHead
    exact (h.symm.trans (congrArg Finset.card W.property)).le

/-- A Schubert cell is in bijection with arbitrary values of the free
entries of its normalized coordinate matrix. -/
def coordinateSchubertCellEquiv (S : Finset (Fin n)) : (SchubertFreeEntry S → ℂ) ≃ CoordinateSchubertCell S where
  toFun a := ⟨(schubertCellMatrix S a).mulVecLin.range, flagPosition_range_schubertCellMatrix S a⟩
  invFun := cellFreeCoordinates
  left_inv a := by
    let W : CoordinateSchubertCell S :=
      ⟨(schubertCellMatrix S a).mulVecLin.range, flagPosition_range_schubertCellMatrix S a⟩
    let B := schubertCellMatrix S a
    funext k
    let i := k.val.2
    let x : S → ℂ := Pi.single i 1
    let v : W.val := ⟨B.mulVecLin x, LinearMap.mem_range_self _ _⟩
    have hNorm : pivotRestriction W.val S v = x := by
      funext j
      exact schubertCellMatrix_mulVec_pivot S a x j
    have hv : schubertPivotVector W i = v := by
      apply (pivotRestrictionEquiv W.val S W.property).injective
      rw [schubertPivotVector, LinearEquiv.apply_symm_apply]
      exact hNorm.symm
    change (schubertPivotVector W i).val k.val.1 = a k
    rw [hv]
    change (B *ᵥ Pi.single i 1) k.val.1 = a k
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    exact schubertCellMatrix_free S a k
  right_inv W := Subtype.ext (range_schubertCellMatrix_cellFreeCoordinates W)

/-- The number of free entries is the size of the index partition. -/
theorem card_schubertFreeEntry (S : Finset (Fin n)) :
    Fintype.card (SchubertFreeEntry S) = (pi S).card := by
  let e := orderedSplit S S.card Sᶜ.card rfl rfl
  let l : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
  let r : Fin Sᶜ.card ≃ ↥(Sᶜ : Finset (Fin n)) := (Sᶜ.orderIsoOfFin rfl).toEquiv
  let F := (Finset.univ : Finset (Fin S.card × Fin Sᶜ.card)).filter
    fun k ↦ e (.inr k.2) < e (.inl k.1)
  let q : ↥F ≃ SchubertFreeEntry S :=
    { toFun := fun x ↦ ⟨((r x.val.2).val, l x.val.1), Finset.mem_compl.mp (r x.val.2).property,
        (Finset.mem_filter.mp x.property).2⟩
      invFun := fun x ↦ ⟨(l.symm x.val.2, r.symm ⟨x.val.1, Finset.mem_compl.mpr x.property.1⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change (r (r.symm ⟨x.val.1, Finset.mem_compl.mpr x.property.1⟩)).val <
            (l (l.symm x.val.2)).val
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact x.property.2⟩⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext (l.symm_apply_apply x.val.1)
        (r.symm_apply_apply x.val.2))
      right_inv := fun x ↦ Subtype.ext (Prod.ext
        (congrArg Subtype.val (r.apply_symm_apply ⟨x.val.1, Finset.mem_compl.mpr x.property.1⟩))
        (l.apply_symm_apply x.val.2)) }
  rw [Fintype.card_congr q.symm, Fintype.card_coe]
  have h := card_pi_selectedSpectralSlots e
  rw [show selectedSpectralSlots e = S from selectedSpectralSlots_orderedSplit S rfl rfl] at h
  exact h.symm

end QtSelection.LR.Horn
