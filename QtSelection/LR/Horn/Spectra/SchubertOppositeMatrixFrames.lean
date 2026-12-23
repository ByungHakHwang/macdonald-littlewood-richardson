import QtSelection.LR.Horn.Spectra.SchubertOppositeBasis

/-!
# Opposite position for two matrix frames

The rows constraining the head and tail steps form a single square
matrix. Nonvanishing of its determinant at every cut gives opposite
flags and hence one coordinate frame for both.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Vectors (n : ℕ) := Fin n → ℂ
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

/-- The rows cutting out the common head and tail step of two frames. -/
def mixedHeadTailMatrix (A C : Square n) (a : ℕ) : Square n :=
  Matrix.of fun i j ↦ if i.val < a then A i j else C i j

private theorem mixedHeadTailMatrix_zero (A C : Square n) : mixedHeadTailMatrix A C 0 = C := by
  ext i j
  simp [mixedHeadTailMatrix]

private theorem mixedHeadTailMatrix_full (A C : Square n) : mixedHeadTailMatrix A C n = A := by
  ext i j
  simp [mixedHeadTailMatrix]

private theorem mixedHeadTailMatrix_mulVec (A C : Square n) (a : ℕ) (v : Vectors n) (i : Fin n) :
    (mixedHeadTailMatrix A C a *ᵥ v) i = if i.val < a then (A *ᵥ v) i else (C *ᵥ v) i := by
  by_cases hi : i.val < a <;> simp [mixedHeadTailMatrix, Matrix.mulVec, dotProduct, hi]

private theorem finrank_comap_frame (T : Vectors n ≃ₗ[ℂ] Vectors n) (W : Submodule ℂ (Vectors n)) :
    Module.finrank ℂ (W.comap T.toLinearMap) = Module.finrank ℂ W := by
  rw [← LinearEquiv.finrank_map_eq T, Submodule.map_comap_eq_of_surjective T.surjective]

private theorem comap_flagCoordinateSubspace_eq_span_basis (b : Module.Basis (Fin n) ℂ (Vectors n))
    (s : Finset (Fin n)) : (flagCoordinateSubspace s).comap b.equivFun.toLinearMap =
      Submodule.span ℂ (b '' (s : Set (Fin n))) := by
  ext v
  rw [Submodule.mem_comap, mem_flagCoordinateSubspace, b.mem_span_image]
  change (∀ i ∉ s, b.equivFun v i = 0) ↔ (↑(b.repr v).support : Set (Fin n)) ⊆ ↑s
  exact ⟨fun h i hi ↦ by_contra fun hn ↦ (Finsupp.mem_support_iff.mp hi) (h i hn),
    fun h i hi ↦ Finsupp.notMem_support_iff.mp fun hs ↦ hi (h hs)⟩

/-- Nonzero mixed determinants give one inverse frame for the head and
tail flags at all their steps. -/
theorem exists_common_frame_of_mixedHeadTail_det_ne_zero (A C : Square n)
    (hDet : ∀ a ≤ n, (mixedHeadTailMatrix A C a).det ≠ 0) :
    ∃ e : Vectors n ≃ₗ[ℂ] Vectors n, ∀ a ≤ n,
      (flagCoordinateSubspace (spectralPrefix n a)).comap C.mulVecLin =
        (flagCoordinateSubspace (spectralPrefix n a)).comap e.toLinearMap ∧
      (flagCoordinateSubspace (spectralPrefix n a)ᶜ).comap A.mulVecLin =
        (flagCoordinateSubspace (spectralPrefix n a)ᶜ).comap e.toLinearMap := by
  let F (a : ℕ) := (flagCoordinateSubspace (spectralPrefix n a)).comap C.mulVecLin
  let G (a : ℕ) := (flagCoordinateSubspace (spectralPrefix n a)ᶜ).comap A.mulVecLin
  have hC : C.det ≠ 0 := by simpa only [mixedHeadTailMatrix_zero] using hDet 0 (Nat.zero_le _)
  have hA : A.det ≠ 0 := by simpa only [mixedHeadTailMatrix_full] using hDet n le_rfl
  let eC := LinearEquiv.ofInjectiveEndo C.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero hC)
  let eA := LinearEquiv.ofInjectiveEndo A.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero hA)
  have hF : Monotone F := fun _ _ h ↦ Submodule.comap_mono (flagCoordinateSubspace_mono
    (fun i hi ↦ (mem_spectralPrefix i).mpr (((mem_spectralPrefix i).mp hi).trans_le h)))
  have hG : Antitone G := fun _ _ h ↦ Submodule.comap_mono (flagCoordinateSubspace_mono (by
    intro i hi
    simp only [Finset.mem_compl, mem_spectralPrefix] at hi ⊢
    exact fun h' ↦ hi (h'.trans_le h)))
  have hFr (a : ℕ) (ha : a ≤ n) : Module.finrank ℂ (F a) = a := by
    change Module.finrank ℂ ((flagCoordinateSubspace (spectralPrefix n a)).comap eC.toLinearMap) = a
    rw [finrank_comap_frame, finrank_flagCoordinateSubspace, card_spectralPrefix ha]
  have hGr (a : ℕ) (ha : a ≤ n) : Module.finrank ℂ (G a) = n-a := by
    change Module.finrank ℂ ((flagCoordinateSubspace (spectralPrefix n a)ᶜ).comap eA.toLinearMap) = n-a
    rw [finrank_comap_frame, finrank_flagCoordinateSubspace, Finset.card_compl, Fintype.card_fin,
      card_spectralPrefix ha]
  have hOpp (a : ℕ) (ha : a ≤ n) : Disjoint (F a) (G a) := by
    rw [disjoint_iff_inf_le]
    intro v hv
    rw [Submodule.mem_bot]
    apply Matrix.mulVec_injective_of_det_ne_zero (hDet a ha)
    rw [Matrix.mulVec_zero]
    funext i
    rw [mixedHeadTailMatrix_mulVec]
    by_cases hi : i.val < a
    · rw [ite_eq_left hi]
      exact (mem_flagCoordinateSubspace _ _).mp hv.2 i
        (fun hs ↦ Finset.mem_compl.mp hs ((mem_spectralPrefix i).mpr hi))
    · rw [ite_eq_right hi]
      exact (mem_flagCoordinateSubspace _ _).mp hv.1 i (fun hs ↦ hi ((mem_spectralPrefix i).mp hs))
  obtain ⟨b, hb⟩ := exists_basis_mem_opposite_flags (Module.finrank_fin_fun ℂ) F G hF hFr hGr hOpp
  refine ⟨b.equivFun, fun a ha ↦ ⟨?_, ?_⟩⟩
  · change F a = _
    apply (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
    · rw [comap_flagCoordinateSubspace_eq_span_basis, Submodule.span_le]
      rintro x ⟨i, hi, rfl⟩
      exact hF (Nat.succ_le_of_lt ((mem_spectralPrefix i).mp hi)) (hb i).1
    · rw [hFr a ha, finrank_comap_frame, finrank_flagCoordinateSubspace, card_spectralPrefix ha]
  · change G a = _
    apply (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
    · rw [comap_flagCoordinateSubspace_eq_span_basis, Submodule.span_le]
      rintro x ⟨i, hi, rfl⟩
      exact hG (Nat.le_of_not_gt fun h ↦ Finset.mem_compl.mp hi ((mem_spectralPrefix i).mpr h)) (hb i).2
    · rw [hGr a ha, finrank_comap_frame, finrank_flagCoordinateSubspace, Finset.card_compl,
        Fintype.card_fin, card_spectralPrefix ha]

end QtSelection.LR.Horn
