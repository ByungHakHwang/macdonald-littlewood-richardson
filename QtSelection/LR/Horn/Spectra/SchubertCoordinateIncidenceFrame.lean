import QtSelection.LR.Horn.Spectra.SchubertRowHeadIncidence
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Coordinate subspaces as steps of a moving frame

A permutation of the inverse frame rows places any chosen coordinate
subspace at the head step of its dimension. The other incidence frames
may remain fixed.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n : ℕ}

private theorem orderedSplit_mem_iff {p q : ℕ} (S : Finset (Fin n))
    (hp : S.card = p) (hq : Sᶜ.card = q) (u : Fin p ⊕ Fin q) :
    orderedSplit S p q hp hq u ∈ S ↔ ∃ i, u = .inl i := by
  let E := orderedSplit S p q hp hq
  change E u ∈ S ↔ _
  have hSel : selectedSpectralSlots E = S := selectedSpectralSlots_orderedSplit S hp hq
  calc
    E u ∈ S ↔ E u ∈ selectedSpectralSlots E := by rw [hSel]
    _ ↔ _ := (mem_selectedSpectralSlots E (E u)).trans (exists_congr fun i ↦
      (Equiv.apply_eq_iff_eq E).trans eq_comm)

/-- Every selected coordinate subspace is the head step, of the same
dimension, of an explicitly reindexed inverse frame. -/
theorem exists_coordinateHead_comap_eq (S : Finset (Fin n))
    (F : Matrix (Fin n) (Fin n) ℂ) (hF : F.det ≠ 0) :
    ∃ G : Matrix (Fin n) (Fin n) ℂ, G.det ≠ 0 ∧
      (coordinateHead n S.card).comap G.mulVecLin = (flagCoordinateSubspace S).comap F.mulVecLin := by
  let H := spectralPrefix n S.card
  have hSn : S.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
  have hH : H.card = S.card := card_spectralPrefix hSn
  have hComp : Hᶜ.card = Sᶜ.card := by simp [Finset.card_compl, hH]
  let X := orderedSplit H S.card Sᶜ.card hH hComp
  let Y := orderedSplit S S.card Sᶜ.card rfl rfl
  let E : Equiv.Perm (Fin n) := X.symm.trans Y
  let P : Matrix (Fin n) (Fin n) ℂ := E.permMatrix ℂ
  have hP : IsUnit P := by
    have h := (Group.isUnit E⁻¹).map (Matrix.permMatrixHom (R := ℂ))
    simpa only [Matrix.permMatrixHom_apply, inv_inv] using h
  refine ⟨P * F, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp hP).ne_zero hF
  · change (flagCoordinateSubspace H).comap (P * F).mulVecLin = _
    ext v
    simp only [Submodule.mem_comap, mem_flagCoordinateSubspace, Matrix.mulVecLin_mul, LinearMap.comp_apply]
    have he (j : Fin n) : E j ∈ S ↔ j ∈ H := by
      obtain ⟨u, rfl⟩ := X.surjective j
      change Y (X.symm (X u)) ∈ S ↔ X u ∈ H
      rw [X.symm_apply_apply]
      exact (orderedSplit_mem_iff S rfl rfl u).trans (orderedSplit_mem_iff H hH hComp u).symm
    have hPVec : P.mulVecLin (F.mulVecLin v) = (F.mulVecLin v) ∘ E :=
      Matrix.permMatrix_mulVec _
    rw [hPVec]
    constructor
    · intro h j hj
      have hJ : E.symm j ∉ H := fun hJ ↦ hj (by simpa only [E.apply_symm_apply] using (he (E.symm j)).mpr hJ)
      simpa only [Function.comp_apply, E.apply_symm_apply] using h (E.symm j) hJ
    · intro h j hj
      exact h (E j) (fun hj' ↦ hj ((he j).mp hj'))

end QtSelection.LR.Horn
