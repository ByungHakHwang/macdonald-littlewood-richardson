import QtSelection.LR.Horn.Spectra.SchubertCoverPivotChart
import QtSelection.LR.Horn.Spectra.SchubertGrassmannianPivotChart

/-!
# Adding and removing the adjacent Schubert pivot entry

The weak larger incidence is an affine line over its smaller pivot
cell inside the chart of the smaller pivots. A transvection adds that
entry and its inverse removes it.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

theorem range_mulVecLin_submatrix_id_colEquiv {ι κ κ' : Type*} [Fintype κ] [Fintype κ']
    (B : Matrix ι κ ℂ) (e : κ' ≃ κ) : (B.submatrix id e).mulVecLin.range = B.mulVecLin.range := by
  ext y
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v ∘ e.symm, (Matrix.submatrix_mulVec_equiv B v (id : ι → ι) e).symm⟩
  · rintro ⟨v, rfl⟩
    refine ⟨v ∘ e, ?_⟩
    change B.submatrix id e *ᵥ (v ∘ e) = B *ᵥ v
    rw [Matrix.submatrix_mulVec_equiv B (v ∘ e) id e]
    simp [Function.comp_assoc]

theorem range_mulVecLin_mul {ι κ κ' : Type*} [Fintype κ] [Fintype κ']
    (F : Matrix ι κ ℂ) (B : Matrix κ κ' ℂ) :
    (F * B).mulVecLin.range = B.mulVecLin.range.map F.mulVecLin := by
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]

theorem transvection_preserves_pivot_block (s t : Fin p → Fin n) (i : Fin p)
    (hAvoid : ∀ j, t j ≠ s i) (B : Matrix (Fin n) (Fin p) ℂ) (c : ℂ) :
    (Matrix.transvection (s i) (t i) c * B).submatrix t id = B.submatrix t id := by
  apply Matrix.ext
  intro j k
  exact Matrix.transvection_mul_apply_of_ne _ _ _ _ (hAvoid j) _ _

theorem transvection_preserves_larger_column_support (s t : Fin p → Fin n) (i : Fin p)
    (hLt : t i < s i) (hChange : ∀ j, j ≠ i → s j = t j)
    (B : Matrix (Fin n) (Fin p) ℂ) (hNorm : B.submatrix t id = 1)
    (hSupport : ∀ j k, t j < k → B k j = 0) (c : ℂ) :
    ∀ j k, s j < k → (Matrix.transvection (s i) (t i) c * B) k j = 0 := by
  intro j k hk
  have htk : t j < k := by
    by_cases he : j = i
    · subst j; exact hLt.trans hk
    · rw [← hChange j he]; exact hk
  by_cases hki : k = s i
  · subst k
    have hji : j ≠ i := fun h ↦ hk.ne (congrArg s h)
    rw [Matrix.transvection_mul_apply_same, hSupport j _ htk]
    have h := congrFun (congrFun hNorm i) j
    change B (t i) j = (1 : Matrix (Fin p) (Fin p) ℂ) i j at h
    rw [h, Matrix.one_apply_ne hji.symm, mul_zero, add_zero]
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hki, hSupport j _ htk]

theorem transvection_subtract_pivotEntry_support (s t : Fin p → Fin n) (i : Fin p)
    (hAdjacent : (s i).val = (t i).val + 1) (hChange : ∀ j, j ≠ i → s j = t j)
    (B : Matrix (Fin n) (Fin p) ℂ) (hNorm : B.submatrix t id = 1)
    (hSupport : ∀ j k, s j < k → B k j = 0) :
    ∀ j k, t j < k → (Matrix.transvection (s i) (t i) (-B (s i) i) * B) k j = 0 := by
  intro j k hk
  by_cases he : k = s i
  · subst k
    rw [Matrix.transvection_mul_apply_same]
    have h := congrFun (congrFun hNorm i) j
    change B (t i) j = (1 : Matrix (Fin p) (Fin p) ℂ) i j at h
    by_cases hj : j = i
    · subst j; rw [h, Matrix.one_apply_eq, mul_one, add_neg_cancel]
    · rw [h, Matrix.one_apply_ne (Ne.symm hj), mul_zero, add_zero]
      exact hSupport j _ (hChange j hj ▸ hk)
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ he]
    apply hSupport
    by_cases hj : j = i
    · subst j
      have hK : k.val ≠ (s i).val := fun h ↦ he (Fin.ext h)
      change (t i).val < k.val at hk
      change (s i).val < k.val
      omega
    · exact hChange j hj ▸ hk

/-- Pivot normalization and echelon support describe exactly the
normalized columns of the corresponding Schubert cell. -/
theorem exists_eq_schubertCellColumns_of_normalized_support (T : Finset (Fin n)) (hT : T.card = p)
    (B : Matrix (Fin n) (Fin p) ℂ) (hNorm : B.submatrix (T.orderEmbOfFin hT) id = 1)
    (hSupport : ∀ i k, T.orderEmbOfFin hT i < k → B k i = 0) :
    ∃ a : SchubertFreeEntry T → ℂ, B = (schubertCellMatrix T a).submatrix id (T.orderIsoOfFin hT) := by
  let e := T.orderIsoOfFin hT
  let t := T.orderEmbOfFin hT
  let a (u : SchubertFreeEntry T) := B u.val.1 (e.symm u.val.2)
  refine ⟨a, Matrix.ext (fun j i ↦ ?_)⟩
  change B j i = schubertCellMatrix T a j (e i)
  by_cases hj : j ∈ T
  · obtain ⟨k, hkj⟩ := e.surjective ⟨j,hj⟩
    have he : j = (e k).val := (congrArg Subtype.val hkj).symm
    conv_lhs => rw [he]
    rw [he, schubertCellMatrix_pivot]
    have h := congrFun (congrFun hNorm k) i
    change B (e k).val i = (1 : Matrix (Fin p) (Fin p) ℂ) k i at h
    simpa only [Pi.single_apply, Matrix.one_apply, e.injective.eq_iff] using h
  · by_cases hlt : j < t i
    · have hFree := schubertCellMatrix_free T a ⟨(j, e i), hj, hlt⟩
      rw [hFree]
      change B j i = B j (e.symm (e i))
      rw [e.symm_apply_apply]
    · have hne : t i ≠ j := fun h ↦ hj (h ▸ (e i).property)
      have hAbove : t i < j := lt_of_le_of_ne (le_of_not_gt hlt) hne
      rw [schubertCellMatrix_above T a (e i) j hAbove, hSupport i j hAbove]

theorem flagPosition_range_of_normalized_column_support (T : Finset (Fin n)) (hT : T.card = p)
    (B : Matrix (Fin n) (Fin p) ℂ) (hNorm : B.submatrix (T.orderEmbOfFin hT) id = 1)
    (hSupport : ∀ i k, T.orderEmbOfFin hT i < k → B k i = 0) :
    flagPosition B.mulVecLin.range (coordinateHead n) = T := by
  obtain ⟨a, rfl⟩ := exists_eq_schubertCellColumns_of_normalized_support T hT B hNorm hSupport
  change flagPosition (n := n) ((schubertCellMatrix T a).submatrix id (T.orderIsoOfFin hT).toEquiv).mulVecLin.range
    (coordinateHead n) = T
  rw [range_mulVecLin_submatrix_id_colEquiv _ (T.orderIsoOfFin hT).toEquiv]
  exact flagPosition_range_schubertCellMatrix T a

end QtSelection.LR.Horn
