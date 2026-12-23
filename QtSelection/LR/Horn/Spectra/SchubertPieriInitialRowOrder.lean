import QtSelection.LR.Horn.Spectra.SchubertPieriInitialResidual

/-!
# Ordering the omitted rows of the initial frame

Choose one permutation sending the omitted rows of the row flag to the
deleted coordinates in the retained flag. Each branch can then order
those rows so its unchanged pivots precede its relative equations.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n q : ℕ}

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- A single row permutation realizes prescribed omitted coordinates of
the correct cardinality. -/
theorem exists_pieriInitialOmissionPermutation (hq : q ≤ n) (D : Finset (Fin n))
    (hD : D.card = n-q) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, σ i ∈ D ↔ i ∉ spectralPrefix n q := by
  classical
  let H := spectralPrefix n q
  have hH : H.card = q := card_spectralPrefix hq
  have hCompl : Dᶜ.card = q := by
    rw [Finset.card_compl,Fintype.card_fin,hD]
    omega
  have hRelevant : Hᶜ.card = D.card := by
    rw [Finset.card_compl,Fintype.card_fin,hH,hD]
  let e : H ≃ ↥(Dᶜ : Finset (Fin n)) := Finset.equivOfCardEq (hH.trans hCompl.symm)
  let g : {i : Fin n // i ∉ H} ≃ {i : Fin n // i ∉ Dᶜ} :=
    (Equiv.subtypeEquivRight (fun i : Fin n ↦ Finset.mem_compl.symm :
      ∀ i : Fin n, i ∉ H ↔ i ∈ Hᶜ)).trans
      ((Finset.equivOfCardEq hRelevant).trans
        (Equiv.subtypeEquivRight (fun i : Fin n ↦ Finset.notMem_compl.symm :
          ∀ i : Fin n, i ∈ D ↔ i ∉ Dᶜ)))
  let C := Equiv.sumCompl (fun i : Fin n ↦ i ∈ H)
  let E := Equiv.sumCompl (fun i : Fin n ↦ i ∈ Dᶜ)
  let σ := C.symm.trans ((e.sumCongr g).trans E)
  refine ⟨σ,fun i ↦ ?_⟩
  change σ i ∈ D ↔ i ∉ H
  by_cases hi : i ∈ H
  · have hσ : σ i = (e ⟨i,hi⟩).val := by
      simp only [σ, C, E, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    have hNot : σ i ∉ D := Finset.mem_compl.mp (hσ ▸ (e ⟨i,hi⟩).property)
    exact ⟨fun h ↦ (hNot h).elim,fun h ↦ (h hi).elim⟩
  · have hσ : σ i = (g ⟨i,hi⟩).val := by
      simp only [σ, C, E, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hi,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
    have hMem : σ i ∈ D := Finset.notMem_compl.mp (hσ ▸ (g ⟨i,hi⟩).property)
    exact ⟨fun _ ↦ hi,fun _ ↦ hMem⟩

/-- The chosen permutation identifies the row subspace with the
coordinate complement of the omissions in the retained frame. -/
theorem coordinateHead_comap_permutedFrame (D : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, σ i ∈ D ↔ i ∉ spectralPrefix n q) (F : Square n) :
    (coordinateHead n q).comap (σ.permMatrix ℂ * F).mulVecLin =
      (flagCoordinateSubspace Dᶜ).comap F.mulVecLin := by
  ext v
  simp only [Submodule.mem_comap, coordinateHead, mem_flagCoordinateSubspace,
    Matrix.mulVecLin_mul, LinearMap.comp_apply]
  have h := Matrix.permMatrix_mulVec (σ := σ) (R := ℂ) (v := F.mulVecLin v)
  change ((∀ i ∉ spectralPrefix n q, ((σ.permMatrix ℂ) *ᵥ F.mulVecLin v) i = 0) ↔
    ∀ i ∉ Dᶜ, (F.mulVecLin v) i = 0)
  rw [h]
  constructor
  · intro hv i hi
    have hD := Finset.notMem_compl.mp hi
    have hδ : σ (σ.symm i) ∈ D := by rwa [Equiv.apply_symm_apply]
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hv (σ.symm i) ((hσ _).mp hδ)
  · intro hv i hi
    exact hv (σ i) (Finset.notMem_compl.mpr ((hσ i).mpr hi))

/-- Reindex the omitted rows in any branch-specific order while using
the same underlying row permutation and frame. -/
def initialPieriOmittedRows (D : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, σ i ∈ D ↔ i ∉ spectralPrefix n q) {ι : Type*} (e : ι ≃ D) :
    ι ≃ PieriOmittedRow n q :=
  e.trans (σ.subtypeEquiv (fun i ↦ (hσ i).symm)).symm

theorem initialPieriOmittedRows_apply (D : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, σ i ∈ D ↔ i ∉ spectralPrefix n q) {ι : Type*} (e : ι ≃ D) (i : ι) :
    σ (initialPieriOmittedRows D σ hσ e i).val = (e i).val := by
  exact congrArg Subtype.val ((σ.subtypeEquiv (fun j ↦ (hσ j).symm)).apply_symm_apply (e i))

end QtSelection.LR.Horn
