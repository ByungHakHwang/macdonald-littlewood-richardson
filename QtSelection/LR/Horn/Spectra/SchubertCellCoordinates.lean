import QtSelection.LR.Horn.Spectra.SchubertPivotCoordinates

/-!
# Normalized coordinate matrices for Schubert cells

The pivot rows are fixed to the identity. Entries above each pivot are
free in nonpivot rows, and entries below its flag step vanish.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Vectors (n : ℕ) := Fin n → ℂ

variable {n : ℕ}

/-- A free entry is in a nonpivot row preceding the column pivot. -/
def SchubertFreeEntry (S : Finset (Fin n)) : Type :=
  {a : Fin n × S // a.1 ∉ S ∧ a.1 < a.2.val}

instance (S : Finset (Fin n)) : Fintype (SchubertFreeEntry S) := by
  unfold SchubertFreeEntry
  infer_instance

/-- The normalized matrix having the specified free entries. -/
def schubertCellMatrix (S : Finset (Fin n)) (a : SchubertFreeEntry S → ℂ) : Matrix (Fin n) S ℂ :=
  Matrix.of fun j i ↦ if hj : j ∈ S then (Pi.single i 1 : S → ℂ) ⟨j, hj⟩ else
    if hlt : j < i.val then a ⟨(j, i), hj, hlt⟩ else 0

@[simp] theorem schubertCellMatrix_pivot (S : Finset (Fin n)) (a : SchubertFreeEntry S → ℂ)
    (i j : S) : schubertCellMatrix S a j.val i = (Pi.single i 1 : S → ℂ) j := by
  simp [schubertCellMatrix, j.property]

@[simp] theorem schubertCellMatrix_above (S : Finset (Fin n)) (a : SchubertFreeEntry S → ℂ)
    (i : S) (j : Fin n) (hj : i.val < j) : schubertCellMatrix S a j i = 0 := by
  by_cases h : j ∈ S
  · have he : (⟨j, h⟩ : S) ≠ i := fun eq ↦ hj.ne (congrArg Subtype.val eq).symm
    change schubertCellMatrix S a (⟨j, h⟩ : S).val i = _
    rw [schubertCellMatrix_pivot, Pi.single_eq_of_ne he]
  · simp [schubertCellMatrix, h, hj.asymm]

@[simp] theorem schubertCellMatrix_free (S : Finset (Fin n)) (a : SchubertFreeEntry S → ℂ)
    (k : SchubertFreeEntry S) : schubertCellMatrix S a k.val.1 k.val.2 = a k := by
  rcases k with ⟨⟨j, i⟩, hj, hlt⟩
  simp [schubertCellMatrix, hj, hlt]

@[simp] theorem schubertCellMatrix_mulVec_pivot (S : Finset (Fin n)) (a : SchubertFreeEntry S → ℂ)
    (x : S → ℂ) (j : S) : (schubertCellMatrix S a *ᵥ x) j.val = x j := by
  classical
  rw [Matrix.mulVec, dotProduct]
  simp only [schubertCellMatrix_pivot, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [ite_eq_right (Ne.symm hi), zero_mul]
  · simp

theorem injective_schubertCellMatrix_mulVecLin (S : Finset (Fin n)) (a : SchubertFreeEntry S → ℂ) :
    Function.Injective (schubertCellMatrix S a).mulVecLin := by
  intro x y h
  funext i
  have he := congrFun h i.val
  change (schubertCellMatrix S a *ᵥ x) i.val = (schubertCellMatrix S a *ᵥ y) i.val at he
  simpa only [schubertCellMatrix_mulVec_pivot] using he

private theorem exists_highest_coordinate_of_mem_flagPosition (W : Submodule ℂ (Vectors n))
    (k : Fin n) (hk : k ∈ flagPosition W (coordinateHead n)) :
    ∃ v ∈ W, v k ≠ 0 ∧ ∀ j > k, v j = 0 := by
  by_contra! hNo
  have hLe : W ⊓ coordinateHead n (k.val+1) ≤ W ⊓ coordinateHead n k.val := by
    intro v hv
    refine ⟨hv.1, (mem_flagCoordinateSubspace _ _).mpr ?_⟩
    intro i hi
    have hK : ∀ j > k, v j = 0 := fun j hj ↦
      (mem_flagCoordinateSubspace _ _).mp hv.2 j (fun hj' ↦
        (show j.val > k.val from hj).not_ge (Nat.le_of_lt_succ ((mem_spectralPrefix j).mp hj')))
    have hkk : v k = 0 := by
      by_contra hn
      obtain ⟨j, hj, hj'⟩ := hNo v hv.1 hn
      exact hj' (hK j hj)
    have hik : k ≤ i := Nat.le_of_not_gt (fun h ↦ hi ((mem_spectralPrefix i).mpr h))
    rcases lt_or_eq_of_le hik with h | rfl
    · exact hK i h
    · exact hkk
  exact (mem_flagPosition W (coordinateHead n) k).mp hk |>.not_ge (Submodule.finrank_mono hLe)

/-- Every normalized matrix with the specified free entries lies in the
Schubert cell at its pivots. -/
theorem flagPosition_range_schubertCellMatrix (S : Finset (Fin n)) (a : SchubertFreeEntry S → ℂ) :
    flagPosition (LinearMap.range (schubertCellMatrix S a).mulVecLin) (coordinateHead n) = S := by
  classical
  ext k
  let B := schubertCellMatrix S a
  let W := LinearMap.range B.mulVecLin
  change k ∈ flagPosition W (coordinateHead n) ↔ k ∈ S
  constructor
  · intro h
    obtain ⟨v, hv, hk, hAbove⟩ := exists_highest_coordinate_of_mem_flagPosition W k h
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hv
    by_contra hNot
    apply hk
    change (B *ᵥ x) k = 0
    rw [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hLt : i.val < k
    · simp [B, schubertCellMatrix_above S a i k hLt]
    · have hGt : k < i.val := lt_of_le_of_ne (le_of_not_gt hLt) (fun h ↦ hNot (h ▸ i.property))
      have hx : x i = 0 := (schubertCellMatrix_mulVec_pivot S a x i).symm.trans (hAbove i.val hGt)
      simp [hx]
  · intro hk
    let i : S := ⟨k, hk⟩
    let x : S → ℂ := Pi.single i 1
    let v := B.mulVecLin x
    have hv : v ∈ W := LinearMap.mem_range_self _ _
    apply mem_flagPosition_of_highest_coordinate hv k
    · change (B *ᵥ x) i.val ≠ 0
      rw [schubertCellMatrix_mulVec_pivot]
      simp [x]
    · intro j hj
      change (B *ᵥ Pi.single i 1) j = 0
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
      exact schubertCellMatrix_above S a i j hj

end QtSelection.LR.Horn
