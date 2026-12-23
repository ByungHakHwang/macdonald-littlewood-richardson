import QtSelection.LR.Horn.Spectra.SchubertOppositeMatrixFrames

/-!
# A continuously chosen common inverse frame near the standard flags

The column for position `i` solves the mixed head-tail equations for
cut `i`, with right side the `i`-th coordinate vector. The resulting
column matrix is invertible near the two identity frames.
-/

noncomputable section

open Filter
open scoped Matrix Topology

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Vectors (n : ℕ) := Fin n → ℂ

variable {n : ℕ}

private def mixedOppositeColumns (A C : Square n) : Square n :=
  Matrix.of fun k i ↦ (mixedHeadTailMatrix A C i.val)⁻¹ k i

private theorem mixedHeadTailMatrix_one_one (a : ℕ) :
    mixedHeadTailMatrix (1 : Square n) 1 a = 1 := by
  ext i j
  simp [mixedHeadTailMatrix]

private theorem continuous_mixedHeadTailMatrix_pair (a : ℕ) :
    Continuous (fun x : Square n × Square n ↦ mixedHeadTailMatrix x.1 x.2 a) := by
  apply continuous_matrix
  intro i j
  let e : Square n → ℂ := fun A ↦ A i j
  have he : Continuous e := (continuous_apply j).comp (continuous_apply i)
  change Continuous (fun x : Square n × Square n ↦ if i.val < a then e x.1 else e x.2)
  by_cases h : i.val < a
  · simp only [ite_eq_left h]
    exact he.comp' continuous_fst
  · simp only [ite_eq_right h]
    exact he.comp' continuous_snd

private theorem continuousAt_inv_square (A : Square n) (hA : A.det ≠ 0) :
    ContinuousAt (fun B : Square n ↦ B⁻¹) A := by
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ hA

private theorem mixedOppositeColumns_one_one : mixedOppositeColumns (1 : Square n) 1 = 1 := by
  ext i j
  change (mixedHeadTailMatrix (1 : Square n) 1 j.val)⁻¹ i j = _
  simp [mixedHeadTailMatrix_one_one]

private theorem continuousAt_mixedOppositeColumns :
    ContinuousAt (fun x : Square n × Square n ↦ mixedOppositeColumns x.1 x.2) (1, 1) := by
  apply continuousAt_pi.2
  intro k
  apply continuousAt_pi.2
  intro i
  let M (x : Square n × Square n) := mixedHeadTailMatrix x.1 x.2 i.val
  have hm : ContinuousAt M (1, 1) := (continuous_mixedHeadTailMatrix_pair i.val).continuousAt
  have hi : (M (1, 1)).det ≠ 0 := by simp [M, mixedHeadTailMatrix_one_one]
  have he : Continuous (fun M : Square n ↦ M k i) := (continuous_apply i).comp (continuous_apply k)
  have hInv : ContinuousAt (fun x ↦ (M x)⁻¹) (1, 1) :=
    ContinuousAt.comp' (f := M) (continuousAt_inv_square (M (1, 1)) hi) hm
  change ContinuousAt (fun x : Square n × Square n ↦ (M x)⁻¹ k i) (1, 1)
  exact ContinuousAt.comp' (f := fun x ↦ (M x)⁻¹) he.continuousAt hInv

private theorem mixedHeadTailMatrix_col_mulVec (A C : Square n) (i : Fin n)
    (hi : (mixedHeadTailMatrix A C i.val).det ≠ 0) :
    mixedHeadTailMatrix A C i.val *ᵥ (mixedOppositeColumns A C).col i = Pi.single i 1 := by
  let M := mixedHeadTailMatrix A C i.val
  have hcol : (mixedOppositeColumns A C).col i = M⁻¹ *ᵥ Pi.single i 1 := by
    rw [Matrix.mulVec_single_one]
    rfl
  rw [hcol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hi), Matrix.one_mulVec]

private theorem column_mem_head_of_mixed (A C : Square n) (i : Fin n)
    (hi : (mixedHeadTailMatrix A C i.val).det ≠ 0) :
    (mixedOppositeColumns A C).col i ∈
      (flagCoordinateSubspace (spectralPrefix n (i.val+1))).comap C.mulVecLin := by
  apply (mem_flagCoordinateSubspace _ _).mpr
  intro k hk
  have hik : i < k := Nat.lt_of_succ_le (Nat.le_of_not_gt ((mem_spectralPrefix k).not.mp hk))
  have h := congrFun (mixedHeadTailMatrix_col_mulVec A C i hi) k
  change ((mixedHeadTailMatrix A C i.val) *ᵥ (mixedOppositeColumns A C).col i) k = (Pi.single i 1 : Vectors n) k at h
  simpa [Matrix.mulVec, dotProduct, mixedHeadTailMatrix, hik.not_gt, hik.ne'] using h

private theorem column_mem_tail_of_mixed (A C : Square n) (i : Fin n)
    (hi : (mixedHeadTailMatrix A C i.val).det ≠ 0) :
    (mixedOppositeColumns A C).col i ∈
      (flagCoordinateSubspace (spectralPrefix n i.val)ᶜ).comap A.mulVecLin := by
  apply (mem_flagCoordinateSubspace _ _).mpr
  intro k hk
  have hki : k < i := (mem_spectralPrefix k).mp (by simpa using hk)
  have h := congrFun (mixedHeadTailMatrix_col_mulVec A C i hi) k
  change ((mixedHeadTailMatrix A C i.val) *ᵥ (mixedOppositeColumns A C).col i) k = (Pi.single i 1 : Vectors n) k at h
  simpa [Matrix.mulVec, dotProduct, mixedHeadTailMatrix, hki, hki.ne] using h

private theorem comap_inv_le_of_column_mem (V : Square n) (hV : V.det ≠ 0)
    (S : Finset (Fin n)) (P : Submodule ℂ (Vectors n)) (hP : ∀ i ∈ S, V.col i ∈ P) :
    (flagCoordinateSubspace S).comap V⁻¹.mulVecLin ≤ P := by
  intro v hv
  let w := V⁻¹ *ᵥ v
  have hw : w ∈ flagCoordinateSubspace S := hv
  have hProd : V *ᵥ w = v := by
    change V *ᵥ (V⁻¹ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hV), Matrix.one_mulVec]
  have hSum : V *ᵥ w = ∑ i, w i • V.col i := by
    funext k
    rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [← hProd, hSum]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ S
  · exact P.smul_mem _ (hP i hi)
  · rw [(mem_flagCoordinateSubspace _ _).mp hw i hi, zero_smul]
    exact P.zero_mem

private theorem finrank_comap_of_square_det (A : Square n) (hA : A.det ≠ 0)
    (W : Submodule ℂ (Vectors n)) : Module.finrank ℂ (W.comap A.mulVecLin) = Module.finrank ℂ W := by
  let e := LinearEquiv.ofInjectiveEndo A.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero hA)
  change Module.finrank ℂ (W.comap e.toLinearMap) = Module.finrank ℂ W
  rw [← LinearEquiv.finrank_map_eq e, Submodule.map_comap_eq_of_surjective e.surjective]

/-- Around the two identity frames one may continuously choose a basis
whose inverse matrix reads both the original head and tail flags. -/
theorem exists_continuousAt_commonMatrixColumns_nhds_one (n : ℕ) :
    ∃ V : Square n × Square n → Square n, V (1, 1) = 1 ∧ ContinuousAt V (1, 1) ∧
      ∀ᶠ x in 𝓝 (1, 1), (V x).det ≠ 0 ∧ ∀ a ≤ n,
        (flagCoordinateSubspace (spectralPrefix n a)).comap x.2.mulVecLin =
          (flagCoordinateSubspace (spectralPrefix n a)).comap (V x)⁻¹.mulVecLin ∧
        (flagCoordinateSubspace (spectralPrefix n a)ᶜ).comap x.1.mulVecLin =
          (flagCoordinateSubspace (spectralPrefix n a)ᶜ).comap (V x)⁻¹.mulVecLin := by
  let V (x : Square n × Square n) := mixedOppositeColumns x.1 x.2
  let R (x : Square n × Square n) := (V x)⁻¹
  have hV₀ : V (1, 1) = 1 := mixedOppositeColumns_one_one
  have hCont : ContinuousAt V (1, 1) := continuousAt_mixedOppositeColumns
  refine ⟨V, hV₀, hCont, ?_⟩
  have hcDet : Continuous (fun A : Square n ↦ A.det) :=
    (continuous_id : Continuous (fun A : Square n ↦ A)).matrix_det
  have hVne : ∀ᶠ x in 𝓝 (1, 1), (V x).det ≠ 0 :=
    (hcDet.continuousAt.comp' hCont).eventually_ne (by simp [hV₀])
  have hMixed : ∀ᶠ x : Square n × Square n in 𝓝 (1, 1),
      ∀ a : Fin (n+1), (mixedHeadTailMatrix x.1 x.2 a.val).det ≠ 0 := by
    rw [Filter.eventually_all]
    intro a
    exact (continuous_mixedHeadTailMatrix_pair a.val).matrix_det.continuousAt.eventually_ne
      (by simp [mixedHeadTailMatrix_one_one])
  filter_upwards [hVne, hMixed] with x hV hM
  have hFull : mixedHeadTailMatrix x.1 x.2 n = x.1 := by
    ext i j
    simp [mixedHeadTailMatrix]
  have hZero : mixedHeadTailMatrix x.1 x.2 0 = x.2 := by
    ext i j
    simp [mixedHeadTailMatrix]
  have hA : x.1.det ≠ 0 := by simpa only [Fin.val_last, hFull] using hM (Fin.last n)
  have hC : x.2.det ≠ 0 := by simpa only [Fin.val_zero, hZero] using hM 0
  have hR : (R x).det ≠ 0 := by
    have hUnit : IsUnit (V x).det := isUnit_iff_ne_zero.mpr hV
    exact (Matrix.isUnit_nonsing_inv_det_iff.mpr hUnit).ne_zero
  refine ⟨hV, fun a _ ↦ ⟨?_, ?_⟩⟩
  · apply (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
    · apply comap_inv_le_of_column_mem (V x) hV
      intro i hi
      have hik := (mem_spectralPrefix i).mp hi
      exact Submodule.comap_mono (flagCoordinateSubspace_mono
        (fun j hj ↦ (mem_spectralPrefix j).mpr
          (((mem_spectralPrefix j).mp hj).trans_le (Nat.succ_le_of_lt hik))))
        (column_mem_head_of_mixed x.1 x.2 i (hM ⟨i.val, i.isLt.trans_le (Nat.le_succ n)⟩))
    · rw [finrank_comap_of_square_det _ hR, finrank_comap_of_square_det _ hC]
  · apply (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
    · apply comap_inv_le_of_column_mem (V x) hV
      intro i hi
      have hik := Nat.le_of_not_gt (fun h ↦ Finset.mem_compl.mp hi ((mem_spectralPrefix i).mpr h))
      exact Submodule.comap_mono (flagCoordinateSubspace_mono
        (fun j hj ↦ Finset.mem_compl.mpr (fun hj' ↦ Finset.mem_compl.mp hj
          ((mem_spectralPrefix j).mpr (((mem_spectralPrefix j).mp hj').trans_le hik)))))
        (column_mem_tail_of_mixed x.1 x.2 i (hM ⟨i.val, i.isLt.trans_le (Nat.le_succ n)⟩))
    · rw [finrank_comap_of_square_det _ hR, finrank_comap_of_square_det _ hA]

end QtSelection.LR.Horn
