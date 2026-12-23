import QtSelection.LR.Horn.Spectra.SpectralCoordinateIncidence
import QtSelection.LR.Horn.Spectra.SchubertLocalMatrixIncidence
import QtSelection.LR.Horn.Spectra.SchubertIncidenceMatrix

/-!
# From a transverse spectral split to all three flags

Transversality supplies a nonempty ordinary open set of inverse-frame
tuples. Constructibility and compactness of incidence witnesses then
give incidence for arbitrary complex inverse frames.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p q : ℕ}

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private theorem matrixFlagKernel_eq_comap (S : Finset (Fin n)) (F : Square n) :
    matrixFlagKernel S F = (flagCoordinateSubspace S).comap F.mulVecLin := by
  ext x
  rw [mem_matrixFlagKernel, Submodule.mem_comap, mem_flagCoordinateSubspace]
  rfl

/-- Negative inertia equality at a split implies the intersection
conditions for arbitrary inverse frames with the same flag indices. -/
theorem coordinateFlagIncidence_of_inertia_eq
    {AL BL : Square p} {AR BR : Square q}
    (hAL : AL.IsHermitian) (hBL : BL.IsHermitian)
    (hAR : AR.IsHermitian) (hBR : BR.IsHermitian)
    {α β γ : Fin n → ℝ} (hα : Antitone α) (hβ : Antitone β) (hγ : StrictAnti γ)
    (eA : SortedSpectralInterleaving α (sortedSpectrum hAL) (sortedSpectrum hAR))
    (eB : SortedSpectralInterleaving β (sortedSpectrum hBL) (sortedSpectrum hBR))
    (eC : SortedSpectralInterleaving γ (sortedSpectrum (hAL.add hBL)) (sortedSpectrum (hAR.add hBR)))
    (hTieA : ∀ i j, sortedSpectrum hAL i = sortedSpectrum hAR j → eA.index (.inl i) < eA.index (.inr j))
    (hTieB : ∀ i j, sortedSpectrum hBL i = sortedSpectrum hBR j → eB.index (.inl i) < eB.index (.inr j))
    (hDim : inertiaCount (-1) (sylvesterDifference_isHermitian hAL hAR) +
      inertiaCount (-1) (sylvesterDifference_isHermitian hBL hBR) =
      inertiaCount (-1) (sylvesterDifference_isHermitian (hAL.add hBL) (hAR.add hBR)))
    (T : Fin 3 → (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    CoordinateFlagIncidence p (splitCoordinateFlagSteps eA.index eB.index eC.index)
      (splitCoordinateFlagDimensions p) T := by
  let S := splitCoordinateFlagSteps eA.index eB.index eC.index
  let k := splitCoordinateFlagDimensions p
  obtain ⟨e, hNear⟩ := exists_eventually_coordinateFlagIncidence_of_inertia_eq hAL hBL hAR hBR
    hα hβ hγ eA eB eC hTieA hTieB hDim
  obtain ⟨U, hU, hU₀, hEvery⟩ :=
    exists_open_matrixCoordinateFlagIncidence_of_eventually p S k (e 0) e hNear
  have hMatrix := forall_exists_plane_finrank_inf_matrixFlagKernel_of_interior
    (fun i : Fin 3 × Fin p ↦ i.1) (fun i ↦ S i.1 i.2) p (fun i ↦ k i.1 i.2)
    hU hU₀ (by
      intro x hx
      obtain ⟨W, hW, hInc⟩ := hEvery x hx
      refine ⟨W, hW, fun i ↦ ?_⟩
      rw [matrixFlagKernel_eq_comap]
      exact hInc i.1 i.2)
  let x : (Fin 3 × Fin n × Fin n) → ℂ := fun a ↦ Matrix.toLin'.symm (T a.1) a.2.1 a.2.2
  obtain ⟨W, hW, hInc⟩ := hMatrix x
  refine ⟨W, hW, fun j i ↦ ?_⟩
  have h := hInc (j, i)
  rw [matrixFlagKernel_eq_comap] at h
  have hM : (schubertFrameMatrix x j).mulVecLin = T j := by
    rw [← Matrix.toLin'_apply']
    change Matrix.toLin' (Matrix.toLin'.symm (T j)) = _
    exact LinearEquiv.apply_symm_apply Matrix.toLin' (T j)
  change k j i ≤ Module.finrank ℂ
    ↥(W ⊓ (flagCoordinateSubspace (S j i)).comap (schubertFrameMatrix x j).mulVecLin) at h
  rw [hM] at h
  exact h

end QtSelection.LR.Horn
