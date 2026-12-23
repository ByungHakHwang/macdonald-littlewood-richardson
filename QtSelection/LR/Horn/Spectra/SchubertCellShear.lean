import QtSelection.LR.Horn.Spectra.SchubertCellEquiv

/-!
# Polynomial changes of coordinates for a Schubert cell

The normalized cell matrix extends to a square change of basis by using
the standard vectors at nonpivot positions. Its difference from the
identity has square zero, giving a polynomial inverse.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Vectors (n : ℕ) := Fin n → ℂ
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ}

/-- Off-pivot entries of the normalized matrix, extended by zero columns. -/
def schubertCellShearPart (S : Finset (Fin n)) (a : SchubertFreeEntry S → ℂ) : Square n :=
  Matrix.of fun i j ↦ if hj : j ∈ S then if i ∈ S then 0 else schubertCellMatrix S a i ⟨j, hj⟩ else 0

theorem schubertCellShearPart_mul_self (S : Finset (Fin n)) (a : SchubertFreeEntry S → ℂ) :
    schubertCellShearPart S a * schubertCellShearPart S a = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k ∈ S
  · by_cases hj : j ∈ S <;> simp [schubertCellShearPart, hk, hj]
  · simp [schubertCellShearPart, hk]

/-- The normalized change of frame from the pivot coordinate plane. -/
def schubertCellShear (S : Finset (Fin n)) (a : SchubertFreeEntry S → ℂ) : Square n :=
  1 + schubertCellShearPart S a

theorem schubertCellShear_mul_sub (S : Finset (Fin n)) (a : SchubertFreeEntry S → ℂ) :
    schubertCellShear S a * (1 - schubertCellShearPart S a) = 1 := by
  rw [schubertCellShear, add_mul, one_mul, mul_sub, mul_one, schubertCellShearPart_mul_self, sub_zero, sub_add_cancel]

theorem sub_mul_schubertCellShear (S : Finset (Fin n)) (a : SchubertFreeEntry S → ℂ) :
    (1 - schubertCellShearPart S a) * schubertCellShear S a = 1 := by
  rw [schubertCellShear, mul_add, mul_one, sub_mul, one_mul, schubertCellShearPart_mul_self, sub_zero, sub_add_cancel]

theorem schubertCellShear_column (S : Finset (Fin n)) (a : SchubertFreeEntry S → ℂ)
    (i : Fin n) (j : S) : schubertCellShear S a i j.val = schubertCellMatrix S a i j := by
  by_cases hi : i ∈ S
  · let k : S := ⟨i, hi⟩
    change schubertCellShear S a k.val j.val = schubertCellMatrix S a k.val j
    have hPart : schubertCellShearPart S a k.val j.val = 0 := by
      simp [schubertCellShearPart, k.property, j.property]
    rw [schubertCellMatrix_pivot, schubertCellShear, Matrix.add_apply, hPart, add_zero]
    by_cases he : k = j
    · rw [show k.val = j.val from congrArg Subtype.val he, Matrix.one_apply_eq]
      simp [he]
    · have hv : k.val ≠ j.val := fun h ↦ he (Subtype.ext h)
      rw [Matrix.one_apply_ne hv, Pi.single_eq_of_ne he]
  · have hne : i ≠ j.val := fun h ↦ hi (h.symm ▸ j.property)
    simp [schubertCellShear, schubertCellShearPart, hi, j.property, hne]

private theorem schubertCellShear_mulVec_support (S : Finset (Fin n)) (a : SchubertFreeEntry S → ℂ)
    (v : Vectors n) (hv : v ∈ flagCoordinateSubspace S) :
    schubertCellShear S a *ᵥ v = schubertCellMatrix S a *ᵥ (fun j : S ↦ v j.val) := by
  funext i
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  calc
    ∑ j, schubertCellShear S a i j * v j = ∑ j ∈ S, schubertCellShear S a i j * v j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro j _ hj
      rw [(mem_flagCoordinateSubspace _ _).mp hv j hj, mul_zero]
    _ = ∑ j : S, schubertCellMatrix S a i j * v j.val := by
      rw [← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [schubertCellShear_column]

/-- The polynomial change of frame sends the pivot coordinate plane to
the cell's actual plane. -/
theorem map_flagCoordinateSubspace_schubertCellShear (S : Finset (Fin n)) (a : SchubertFreeEntry S → ℂ) :
    (flagCoordinateSubspace S).map (schubertCellShear S a).mulVecLin =
      (schubertCellMatrix S a).mulVecLin.range := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun j : S ↦ x j.val, (schubertCellShear_mulVec_support S a x hx).symm⟩
  · rintro ⟨x, rfl⟩
    let y := (flagCoordinateSubspaceEquiv S).symm x
    have hy : (fun j : S ↦ y.val j.val) = x := (flagCoordinateSubspaceEquiv S).apply_symm_apply x
    exact ⟨y.val, y.property, (schubertCellShear_mulVec_support S a y.val y.property).trans
      (congrArg (fun z ↦ schubertCellMatrix S a *ᵥ z) hy)⟩

end QtSelection.LR.Horn
