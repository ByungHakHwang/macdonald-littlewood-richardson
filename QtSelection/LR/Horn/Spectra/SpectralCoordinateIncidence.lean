import QtSelection.LR.Horn.Spectra.SchubertCoordinateIncidence

/-!
# Local incidence for the ordered spectral inverse frames
-/

noncomputable section

open Filter
open scoped Topology Matrix

namespace QtSelection.LR.Horn

private abbrev Vectors (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n p q : ℕ}

private theorem splitSpectralFlagLeft_finrank_ordered {A : Square p}
    (hA : A.IsHermitian) (e : Fin p ⊕ Fin q ≃ Fin n)
    (s : Finset (Fin n)) (T : Finset (Fin p))
    (hT : ∀ i : Fin p, e (.inl i) ∈ s ↔ i ∈ T) :
    Module.finrank ℂ (splitSpectralFlagLeft hA e s) = T.card := by
  rw [splitSpectralFlagLeft, finrank_spectralSubspace]
  congr 1
  ext i
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hT i

private theorem splitSpectralFlagLeft_finrank_ordered_tail {A : Square p}
    (hA : A.IsHermitian) (e : Fin p ⊕ Fin q ≃ Fin n)
    (hm : StrictMono fun i : Fin p ↦ e (.inl i)) (i : Fin p) :
    Module.finrank ℂ (splitSpectralFlagLeft hA e (Finset.Ici (e (.inl i)))) = p-i.val := by
  rw [splitSpectralFlagLeft_finrank_ordered hA e _ (Finset.Ici i)
    (fun j ↦ by simpa only [Finset.mem_Ici] using hm.le_iff_le), Fin.card_Ici]

private theorem splitSpectralFlagLeft_finrank_ordered_head {A : Square p}
    (hA : A.IsHermitian) (e : Fin p ⊕ Fin q ≃ Fin n)
    (hm : StrictMono fun i : Fin p ↦ e (.inl i)) (i : Fin p) :
    Module.finrank ℂ (splitSpectralFlagLeft hA e (Finset.Iic (e (.inl i)))) = i.val+1 := by
  rw [splitSpectralFlagLeft_finrank_ordered hA e _ (Finset.Iic i)
    (fun j ↦ by simpa only [Finset.mem_Iic] using hm.le_iff_le), Fin.card_Iic]

/-- The two input tail flags and the output head flag of a common split. -/
def splitCoordinateFlagSteps (eA eB eC : Fin p ⊕ Fin q ≃ Fin n) :
    Fin 3 → Fin p → Finset (Fin n) :=
  ![fun i ↦ Finset.Ici (eA (.inl i)), fun i ↦ Finset.Ici (eB (.inl i)),
    fun i ↦ Finset.Iic (eC (.inl i))]

/-- The tail and head intersection dimensions for the ordered split. -/
def splitCoordinateFlagDimensions (p : ℕ) : Fin 3 → Fin p → ℕ :=
  ![fun i ↦ p-i.val, fun i ↦ p-i.val, fun i ↦ i.val+1]

private theorem comap_splitSpectralFlag_eq {A : Square p} {B : Square q}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (e : Fin p ⊕ Fin q ≃ Fin n)
    (s : Finset (Fin n)) (T : (Vectors p × Vectors q) →L[ℂ] (Vectors p × Vectors q)) :
    (splitSpectralFlag hA hB e s).comap T.toLinearMap =
      (flagCoordinateSubspace s).comap
        ((splitSpectralFrame hA hB e).toContinuousLinearMap.comp T).toLinearMap := by
  rw [splitSpectralFlag_eq_comap_frame hA hB e s]
  ext x
  rfl

/-- A degree split with left-first input ties realizes the standard ordered
Schubert incidences on a neighborhood of its three inverse frames. -/
theorem exists_eventually_coordinateFlagIncidence_of_inertia_eq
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
      inertiaCount (-1) (sylvesterDifference_isHermitian (hAL.add hBL) (hAR.add hBR))) :
    ∃ e : Fin 3 → (Vectors p × Vectors q) ≃L[ℂ] (Fin n → ℂ),
      ∀ᶠ T : Fin 3 → (Vectors p × Vectors q) →L[ℂ] (Fin n → ℂ)
          in 𝓝 (fun j ↦ (e j).toContinuousLinearMap),
        CoordinateFlagIncidence p (splitCoordinateFlagSteps eA.index eB.index eC.index)
          (splitCoordinateFlagDimensions p) (fun j ↦ (T j).toLinearMap) := by
  let e : Fin 3 → (Vectors p × Vectors q) ≃L[ℂ] (Fin n → ℂ) :=
    ![splitSpectralFrame hAL hAR eA.index, splitSpectralFrame hBL hBR eB.index,
      splitSpectralFrame (hAL.add hBL) (hAR.add hBR) eC.index]
  refine ⟨e, eventually_coordinateFlagIncidence_of_block_perturbations _ _ _ e ?_⟩
  filter_upwards [eventually_exists_spectralFlagIncidence_of_inertia_eq hAL hBL hAR hBR
    hα hβ hγ eA eB eC hTieA hTieB hDim] with P hP
  obtain ⟨X, hX, hA, hB, hC⟩ := hP
  refine ⟨X, hX, ?_⟩
  intro j i
  fin_cases j
  · change p-i.val ≤ Module.finrank ℂ ↥(X ⊓ (flagCoordinateSubspace
        (Finset.Ici (eA.index (.inl i)))).comap
        ((splitSpectralFrame hAL hAR eA.index).toContinuousLinearMap.comp
          (flagPerturbationOperator P.1.1)).toLinearMap)
    rw [← comap_splitSpectralFlag_eq hAL hAR eA.index _ (flagPerturbationOperator P.1.1)]
    simpa only [splitSpectralFlagLeft_finrank_ordered_tail hAL eA.index eA.left_mono] using hA i
  · change p-i.val ≤ Module.finrank ℂ ↥(X ⊓ (flagCoordinateSubspace
        (Finset.Ici (eB.index (.inl i)))).comap
        ((splitSpectralFrame hBL hBR eB.index).toContinuousLinearMap.comp
          (flagPerturbationOperator P.1.2)).toLinearMap)
    rw [← comap_splitSpectralFlag_eq hBL hBR eB.index _ (flagPerturbationOperator P.1.2)]
    simpa only [splitSpectralFlagLeft_finrank_ordered_tail hBL eB.index eB.left_mono] using hB i
  · change i.val+1 ≤ Module.finrank ℂ ↥(X ⊓ (flagCoordinateSubspace
        (Finset.Iic (eC.index (.inl i)))).comap
        ((splitSpectralFrame (hAL.add hBL) (hAR.add hBR) eC.index).toContinuousLinearMap.comp
          (flagPerturbationOperator P.2)).toLinearMap)
    rw [← comap_splitSpectralFlag_eq (hAL.add hBL) (hAR.add hBR) eC.index _
      (flagPerturbationOperator P.2)]
    simpa only [splitSpectralFlagLeft_finrank_ordered_head (hAL.add hBL) eC.index eC.left_mono] using hC i

end QtSelection.LR.Horn
