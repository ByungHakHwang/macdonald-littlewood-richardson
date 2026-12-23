import QtSelection.LR.Horn.Spectra.SchubertFrameGlobalization
import QtSelection.LR.Horn.Spectra.SchubertOppositeMatrixFrames
import QtSelection.LR.Horn.Spectra.SpectralCoordinateIncidence

/-!
# Testing Schubert incidence with standard head and tail flags

Two frames vary in a nonempty open set of opposite pairs. A simultaneous
basis turns their flags into the standard head and tail flags and changes
the third frame by a linear equivalence. Incidence on this open set then
extends to all frames.
-/

noncomputable section

open Set

namespace QtSelection.LR.Horn

private abbrev Vectors (n : ℕ) := Fin n → ℂ
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n p q : ℕ}

private theorem prefix_succ_eq_Iic (i : Fin n) : spectralPrefix n (i.val+1) = Finset.Iic i := by
  ext j
  simp only [mem_spectralPrefix, Nat.lt_succ_iff, Finset.mem_Iic]
  rfl

private theorem compl_prefix_eq_Ici (i : Fin n) : (spectralPrefix n i.val)ᶜ = Finset.Ici i := by
  ext j
  simp only [Finset.mem_compl, mem_spectralPrefix, not_lt, Finset.mem_Ici]
  rfl

private theorem finrank_comap_linearEquiv (e : Vectors n ≃ₗ[ℂ] Vectors n) (W : Submodule ℂ (Vectors n)) :
    Module.finrank ℂ (W.comap e.toLinearMap) = Module.finrank ℂ W := by
  rw [← LinearEquiv.finrank_map_eq e, Submodule.map_comap_eq_of_surjective e.surjective]

/-- If the middle frame is arbitrary, universal incidence can be tested
with the first tail flag and last head flag in standard coordinates. -/
theorem coordinateFlagIncidence_of_standard_head_tail (eA eB eC : Fin p ⊕ Fin q ≃ Fin n)
    (hStandard : ∀ B : Vectors n →ₗ[ℂ] Vectors n,
      CoordinateFlagIncidence p (splitCoordinateFlagSteps eA eB eC) (splitCoordinateFlagDimensions p)
        ![LinearMap.id, B, LinearMap.id])
    (T : Fin 3 → Vectors n →ₗ[ℂ] Vectors n) :
    CoordinateFlagIncidence p (splitCoordinateFlagSteps eA eB eC) (splitCoordinateFlagDimensions p) T := by
  let P := Fin 3 × Fin n × Fin n → ℂ
  let M (x : P) (a : ℕ) := mixedHeadTailMatrix (schubertFrameMatrix x 0) (schubertFrameMatrix x 2) a
  let O : Set P := {x | ∀ a : Fin (n+1), (M x a.val).det ≠ 0}
  have hOpen : IsOpen O := by
    have he : O = ⋂ a : Fin (n+1), {x | (M x a.val).det ≠ 0} := by ext x; simp [O]
    rw [he]
    apply isOpen_iInter_of_finite
    intro a
    have hCont : Continuous (fun x : P ↦ M x a.val) := by
      apply continuous_matrix
      intro i j
      change Continuous (fun x : P ↦ if i.val < a.val then x (0,i,j) else x (2,i,j))
      by_cases h : i.val < a.val
      · simpa only [ite_eq_left h] using (continuous_apply (0,i,j) : Continuous fun x : P ↦ x (0,i,j))
      · simpa only [ite_eq_right h] using (continuous_apply (2,i,j) : Continuous fun x : P ↦ x (2,i,j))
    exact isOpen_ne_fun hCont.matrix_det continuous_const
  have hNonempty : O.Nonempty := by
    let xId : P := fun i ↦ (1 : Square n) i.2.1 i.2.2
    refine ⟨xId, fun a ↦ ?_⟩
    have he : M xId a.val = 1 := by
      ext i j
      change (if i.val < a.val then (1 : Square n) i j else (1 : Square n) i j) = _
      rw [ite_self]
    rw [he, Matrix.det_one]
    exact one_ne_zero
  apply coordinateFlagIncidence_of_open_matrix p _ _ hOpen hNonempty _ T
  intro x hx
  obtain ⟨e, he⟩ := exists_common_frame_of_mixedHeadTail_det_ne_zero
    (schubertFrameMatrix x 0) (schubertFrameMatrix x 2) (fun a ha ↦ hx ⟨a, Nat.lt_succ_of_le ha⟩)
  let Q := (schubertFrameMatrix x 1).mulVecLin
  let B := Q.comp e.symm.toLinearMap
  obtain ⟨W, hW, hFlag⟩ := hStandard B
  let X := W.comap e.toLinearMap
  have hDim (V : Submodule ℂ (Vectors n)) :
      Module.finrank ℂ ↥(X ⊓ V.comap e.toLinearMap) = Module.finrank ℂ ↥(W ⊓ V) := by
    change Module.finrank ℂ ↥(W.comap e.toLinearMap ⊓ V.comap e.toLinearMap) = _
    rw [← Submodule.comap_inf, finrank_comap_linearEquiv]
  have hB (S : Finset (Fin n)) : ((flagCoordinateSubspace S).comap B).comap e.toLinearMap =
      (flagCoordinateSubspace S).comap Q := by
    rw [← Submodule.comap_comp]
    congr 1
    apply LinearMap.ext
    intro v
    change Q (e.symm (e v)) = Q v
    rw [e.symm_apply_apply]
  refine ⟨X, (finrank_comap_linearEquiv e W).trans hW, fun j i ↦ ?_⟩
  fin_cases j
  · let k := eA (.inl i)
    have hTail := (he k.val k.isLt.le).2
    rw [compl_prefix_eq_Ici] at hTail
    change p-i.val ≤ Module.finrank ℂ
      ↥(X ⊓ (flagCoordinateSubspace (Finset.Ici k)).comap (schubertFrameMatrix x 0).mulVecLin)
    rw [hTail, hDim]
    have hf := hFlag 0 i
    change p-i.val ≤ Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace (Finset.Ici k)).comap LinearMap.id) at hf
    rwa [Submodule.comap_id] at hf
  · let k := eB (.inl i)
    change p-i.val ≤ Module.finrank ℂ ↥(X ⊓ (flagCoordinateSubspace (Finset.Ici k)).comap Q)
    rw [← hB, hDim]
    exact hFlag 1 i
  · let k := eC (.inl i)
    have hHead := (he (k.val+1) (Nat.succ_le_of_lt k.isLt)).1
    rw [prefix_succ_eq_Iic] at hHead
    change i.val+1 ≤ Module.finrank ℂ
      ↥(X ⊓ (flagCoordinateSubspace (Finset.Iic k)).comap (schubertFrameMatrix x 2).mulVecLin)
    rw [hHead, hDim]
    have hf := hFlag 2 i
    change i.val+1 ≤ Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace (Finset.Iic k)).comap LinearMap.id) at hf
    rwa [Submodule.comap_id] at hf

end QtSelection.LR.Horn
