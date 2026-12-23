import QtSelection.LR.Horn.Spectra.SpectralCoordinateIncidence
import QtSelection.LR.Horn.Spectra.SchubertTrace

/-!
# Universal inverse-frame incidence gives a spectral inequality

For any Hermitian pair, evaluate an all-frame incidence statement in its
two eigenvector flags and the eigenvector flag of its sum. Compression
of the three matrices to the common plane gives the trace inequality.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Vectors (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n p q : ℕ}

private def sortedSpectralCoordinates {A : Square n} (hA : A.IsHermitian) :
    Vectors n ≃ₗ[ℂ] (Fin n → ℂ) :=
  (sortedEigenbasis hA).repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ _)

private theorem spectralSubspace_eq_comap_sortedCoordinates {A : Square n}
    (hA : A.IsHermitian) (s : Finset (Fin n)) :
    spectralSubspace hA s =
      (flagCoordinateSubspace s).comap (sortedSpectralCoordinates hA).toLinearMap := by
  classical
  let e := (sortedEigenbasis hA).toBasis
  ext v
  change v ∈ Submodule.span ℂ (e '' (s : Set (Fin n))) ↔ _
  rw [e.mem_span_image, Submodule.mem_comap, mem_flagCoordinateSubspace]
  change (↑(e.repr v).support : Set (Fin n)) ⊆ ↑s ↔ ∀ j ∉ s, e.repr v j = 0
  exact ⟨fun h j hj ↦ Finsupp.notMem_support_iff.mp (fun h' ↦ hj (h h')),
    fun h j hj ↦ by_contra fun h' ↦ (Finsupp.mem_support_iff.mp hj) (h j h')⟩

theorem finrank_comap_of_linearEquiv
    {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (e : E ≃ₗ[ℂ] F) (W : Submodule ℂ F) :
    Module.finrank ℂ (W.comap e.toLinearMap) = Module.finrank ℂ W := by
  rw [(Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq,
    Submodule.map_comap_eq_of_surjective e.surjective]

private def leftSpectralSlotEquiv (e : Fin p ⊕ Fin q ≃ Fin n) : Fin p ≃ selectedSpectralSlots e :=
  Equiv.ofBijective
    (fun i ↦ ⟨e (.inl i), (mem_selectedSpectralSlots e _).mpr ⟨i, rfl⟩⟩)
    ⟨fun _ _ h ↦ Sum.inl.inj (e.injective (congrArg Subtype.val h)), fun k ↦ by
      obtain ⟨i, hi⟩ := (mem_selectedSpectralSlots e _).mp k.property
      exact ⟨i, Subtype.ext hi⟩⟩

/-- The three ordered index lists of an all-frame incidence satisfy their
upper trace inequality for any Hermitian realization. -/
theorem spectralSum_le_of_all_splitCoordinateFlagIncidence
    (eA eB eC : Fin p ⊕ Fin q ≃ Fin n)
    (hInc : ∀ T : Fin 3 → (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ),
      CoordinateFlagIncidence p (splitCoordinateFlagSteps eA eB eC)
        (splitCoordinateFlagDimensions p) T)
    {α β γ : Fin n → ℝ} (hSpec : HermitianSpectra α β γ) :
    (∑ k ∈ selectedSpectralSlots eC, γ k) ≤
      (∑ i ∈ selectedSpectralSlots eA, α i) + ∑ j ∈ selectedSpectralSlots eB, β j := by
  obtain ⟨A, B, hA, hB, rfl, rfl, rfl⟩ := hSpec
  let e := WithLp.linearEquiv 2 ℂ (Fin n → ℂ)
  let tA := ((sortedSpectralCoordinates hA).comp e.symm.toLinearMap)
  let tB := ((sortedSpectralCoordinates hB).comp e.symm.toLinearMap)
  let tC := ((sortedSpectralCoordinates (hA.add hB)).comp e.symm.toLinearMap)
  obtain ⟨W, hW, hDims⟩ := hInc ![tA, tB, tC]
  let V := W.comap e.toLinearMap
  have hV : Module.finrank ℂ V = p := (finrank_comap_of_linearEquiv e W).trans hW
  have hLocal {D : Square n} (hD : D.IsHermitian) (s : Finset (Fin n)) :
      Module.finrank ℂ ↥(V ⊓ spectralSubspace hD s) =
        Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace s).comap
          (((sortedSpectralCoordinates hD).comp e.symm.toLinearMap))) := by
    let f := ((sortedSpectralCoordinates hD).comp e.symm.toLinearMap)
    have he : spectralSubspace hD s =
        ((flagCoordinateSubspace s).comap f).comap e.toLinearMap := by
      rw [spectralSubspace_eq_comap_sortedCoordinates hD s, ← Submodule.comap_comp]
      congr 1
    rw [he]
    change Module.finrank ℂ ↥(W.comap e.toLinearMap ⊓
      ((flagCoordinateSubspace s).comap f).comap e.toLinearMap) = _
    rw [← Submodule.comap_inf]
    exact finrank_comap_of_linearEquiv e _
  apply classical_sum_le_of_spectralSubspace_finrank hA hB _ _ _ hV
    (Fin.revPerm.trans (leftSpectralSlotEquiv eA)) (Fin.revPerm.trans (leftSpectralSlotEquiv eB))
    (leftSpectralSlotEquiv eC)
  · intro i
    have hi := hDims 0 i.rev
    change p-i.rev.val ≤ Module.finrank ℂ
      ↥(W ⊓ (flagCoordinateSubspace (Finset.Ici (eA (.inl i.rev)))).comap tA) at hi
    have hv : p - i.rev.val = i.val+1 := by
      rw [Fin.val_rev]
      omega
    rw [hv, ← hLocal hA] at hi
    exact hi
  · intro i
    have hi := hDims 1 i.rev
    change p-i.rev.val ≤ Module.finrank ℂ
      ↥(W ⊓ (flagCoordinateSubspace (Finset.Ici (eB (.inl i.rev)))).comap tB) at hi
    have hv : p - i.rev.val = i.val+1 := by
      rw [Fin.val_rev]
      omega
    rw [hv, ← hLocal hB] at hi
    exact hi
  · intro i
    have hi := hDims 2 i
    change i.val+1 ≤ Module.finrank ℂ
      ↥(W ⊓ (flagCoordinateSubspace (Finset.Iic (eC (.inl i)))).comap tC) at hi
    rw [← hLocal (hA.add hB)] at hi
    exact hi

end QtSelection.LR.Horn
