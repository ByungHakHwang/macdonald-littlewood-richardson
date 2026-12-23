import QtSelection.LR.Horn.Spectra.SchubertChevalleyBoundary

/-!
# Coordinates near a codimension-one Schubert stratum

Normalize at the pivots of the smaller stratum. When the larger position
list stays between successive smaller pivots, its Schubert locus has
linear column support conditions in this chart. In particular, increasing
one pivot by one permits one further entry, and its pivot minor is that
entry itself.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- A codimension-one weak Schubert boundary drops one position by exactly
one. Its positions therefore separate the column conditions of the larger
locus in the pivot chart. -/
theorem exists_single_pivot_change_of_pi_card_add_one {S T : Finset (Fin n)} (hS : S.card = p)
    (hT : T.card = p) (hLe : pi T ≤ pi S) (hSize : (pi T).card+1 = (pi S).card) :
    ∃ i : Fin p, ((S.orderEmbOfFin hS) i).val = ((T.orderEmbOfFin hT) i).val+1 ∧
      (∀ j, j ≠ i → (S.orderEmbOfFin hS) j = (T.orderEmbOfFin hT) j) ∧
      ∀ j k, j < k → (S.orderEmbOfFin hS) j < (T.orderEmbOfFin hT) k := by
  let s := S.orderEmbOfFin hS
  let t := T.orderEmbOfFin hT
  let δ (i : Fin p) := (s i).val - (t i).val
  have hSlots (i : Fin p) : t i ≤ s i := slots_le_of_pi_le T S hT hS hLe i
  have hSum : ∑ i, δ i = 1 := by
    change (∑ i, ((s i).val - (t i).val)) = 1
    rw [Finset.sum_tsub_distrib _ (fun i _ ↦ (show (t i).val ≤ (s i).val from hSlots i))]
    change (∑ i : Fin p, ((S.orderEmbOfFin hS) i).val) - (∑ i : Fin p, ((T.orderEmbOfFin hT) i).val) = 1
    rw [sum_positions_eq_card_pi_add S hS, sum_positions_eq_card_pi_add T hT]
    omega
  obtain ⟨i, hi⟩ : ∃ i : Fin p, δ i ≠ 0 := by
    by_contra! hZero
    simp only [hZero, Finset.sum_const_zero, Nat.zero_ne_one] at hSum
  have hSum' := Finset.sum_erase_add Finset.univ δ (Finset.mem_univ i)
  rw [hSum] at hSum'
  have hδ : δ i = 1 := by omega
  have hRest : ∑ j ∈ Finset.univ.erase i, δ j = 0 := by omega
  have hEq (j : Fin p) (hj : j ≠ i) : s j = t j := by
    have hBound := Finset.single_le_sum (f := δ) (fun a _ ↦ Nat.zero_le (δ a))
      (show j ∈ Finset.univ.erase i from Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
    rw [hRest] at hBound
    apply Fin.ext
    have hj' := hSlots j
    change (t j).val ≤ (s j).val at hj'
    change (s j).val - (t j).val ≤ 0 at hBound
    omega
  refine ⟨i, ?_, hEq, ?_⟩
  · change (s i).val = (t i).val+1
    have hi' := hSlots i
    change (t i).val ≤ (s i).val at hi'
    change (s i).val - (t i).val = 1 at hδ
    omega
  · intro j k hjk
    by_cases hk : k = i
    · rw [hEq j (fun he ↦ hjk.ne (he.trans hk.symm))]
      exact t.strictMono hjk
    · rw [← hEq k hk]
      exact s.strictMono hjk

private theorem read_normalizedPivot (B : Matrix (Fin n) (Fin p) ℂ) (t : Fin p → Fin n)
    (ht : B.submatrix t id = 1) (v : Fin p → ℂ) (i : Fin p) : (B.mulVecLin v) (t i) = v i := by
  change ((B.submatrix t id) *ᵥ v) i = _
  rw [ht, Matrix.one_mulVec]

private theorem inf_range_rank_eq_comap (f : (Fin p → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (hf : Function.Injective f) (P : Submodule ℂ (Fin n → ℂ)) :
    Module.finrank ℂ ↥(f.range ⊓ P) = Module.finrank ℂ (P.comap f) := by
  have hImage : (P.comap f).map f = f.range ⊓ P := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, rfl⟩, hw⟩
    · rintro ⟨⟨w, rfl⟩, hw⟩
      exact ⟨w, hw, rfl⟩
  rw [← hImage]
  exact (Submodule.equivMapOfInjective f hf (P.comap f)).finrank_eq.symm

/-- In a normalized pivot chart separated by the desired positions, the
weak Schubert locus is specified by column support alone. -/
theorem coordinateHeadSchubertIncidence_iff_normalized_column_support
    (s t : Fin p → Fin n) (hs : StrictMono s) (hSep : ∀ i j, i < j → s i < t j)
    (B : Matrix (Fin n) (Fin p) ℂ) (hB : B.submatrix t id = 1) :
    CoordinateHeadSchubertIncidence (Finset.univ.image s) B.mulVecLin.range ↔
      ∀ i k, s i < k → B k i = 0 := by
  let Q (i : Fin p) := flagCoordinateSubspace (Finset.Iic (s i))
  let P (i : Fin p) := flagCoordinateSubspace (Finset.Iic i)
  have hf : Function.Injective B.mulVecLin := by
    intro v w he
    funext i
    exact (read_normalizedPivot B t hB v i).symm.trans ((congrFun he (t i)).trans (read_normalizedPivot B t hB w i))
  have hQ (i : Fin p) : (Q i).comap B.mulVecLin ≤ P i := by
    intro v hv
    apply (mem_flagCoordinateSubspace _ _).mpr
    intro j hj
    have hlt : i < j := lt_of_not_ge (fun hij ↦ hj (Finset.mem_Iic.mpr hij))
    rw [← read_normalizedPivot B t hB v j]
    exact (mem_flagCoordinateSubspace _ _).mp hv (t j) (fun hj' ↦
      (hSep i j hlt).not_ge (Finset.mem_Iic.mp hj'))
  have hDim (i : Fin p) : Module.finrank ℂ (P i) = i.val+1 := by
    change Module.finrank ℂ (flagCoordinateSubspace (Finset.Iic i)) = i.val+1
    rw [finrank_flagCoordinateSubspace, Fin.card_Iic]
  constructor
  · intro h i k hk
    let a := (s i).val+1
    have hIic : (Finset.univ.filter fun j ↦ (s j).val < a) = Finset.Iic i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
      change (s j).val < (s i).val+1 ↔ j ≤ i
      rw [Nat.lt_succ_iff]
      exact hs.le_iff_le
    have hBound := h a (Nat.succ_le_of_lt (s i).isLt)
    rw [card_prefix_image s hs.injective, hIic, Fin.card_Iic, show coordinateHead n a = Q i from coordinateHead_eq_Iic _,
      inf_range_rank_eq_comap _ hf] at hBound
    have hEq : (Q i).comap B.mulVecLin = P i :=
      Submodule.eq_of_le_of_finrank_le (hQ i) ((hDim i).le.trans hBound)
    have hv : (Pi.single i (1 : ℂ)) ∈ P i := by
      apply (mem_flagCoordinateSubspace _ _).mpr
      intro j hj
      exact Pi.single_eq_of_ne (fun he : j = i ↦ hj (Finset.mem_Iic.mpr he.le)) _
    rw [← hEq] at hv
    have hZero := (mem_flagCoordinateSubspace _ _).mp hv k (by simpa only [Finset.mem_Iic] using hk.not_ge)
    change (B *ᵥ Pi.single i 1) k = 0 at hZero
    rw [Matrix.mulVec_single_one] at hZero
    exact hZero
  · intro h k _
    have hBound := prefix_bound_of_headBounds hs (1 : Matrix (Fin n) (Fin n) ℂ) B.mulVecLin.range (by
      intro i
      rw [Matrix.mulVecLin_one, Submodule.comap_id, inf_range_rank_eq_comap _ hf, ← hDim i]
      apply Submodule.finrank_mono
      intro v hv
      apply (mem_flagCoordinateSubspace _ _).mpr
      intro j hj
      have hj' : s i < j := lt_of_not_ge (fun hle ↦ hj (Finset.mem_Iic.mpr hle))
      change (B *ᵥ v) j = 0
      rw [Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero
      intro t _
      by_cases hti : t ≤ i
      · rw [h t j ((hs.monotone hti).trans_lt hj'), zero_mul]
      · rw [(mem_flagCoordinateSubspace _ _).mp hv t (fun ht ↦ hti (Finset.mem_Iic.mp ht)), mul_zero]) k
    rw [Matrix.mulVecLin_one, Submodule.comap_id] at hBound
    exact hBound

/-- Replacing just one normalized pivot row reads that row's diagonal
entry as the determinant. -/
theorem det_submatrix_eq_entry_of_single_pivot_change (s t : Fin p → Fin n) (i : Fin p)
    (hChange : ∀ j, j ≠ i → s j = t j) (B : Matrix (Fin n) (Fin p) ℂ) (hB : B.submatrix t id = 1) :
    (B.submatrix s id).det = B (s i) i := by
  let M : Matrix (Fin p) (Fin p) ℂ := 1
  let v (j : Fin p) := B (s i) j
  have hM : B.submatrix s id = M.updateRow i v := by
    ext j k
    by_cases h : j = i
    · subst j; simp [v]
    · rw [Matrix.updateRow_ne h]
      change B (s j) k = M j k
      rw [hChange j h]
      exact congrFun (congrFun hB j) k
  have hSum : (∑ j, v j • M j) = v := by
    funext j
    simp [M, Matrix.one_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (B.submatrix s id).det = (M.updateRow i (∑ j, v j • M j)).det := by rw [hM, hSum]
    _ = B (s i) i := by rw [Matrix.det_updateRow_sum]; simp [M, v]

end QtSelection.LR.Horn
