import QtSelection.LR.Horn.Spectra.SchubertSplitSingleton
import QtSelection.LR.Horn.Spectra.SpectralCoordinateIncidence
import QtSelection.LR.Horn.Spectra.SchubertLocalMatrixIncidence
import QtSelection.LR.Horn.Spectra.SchubertGenericUniqueness

/-!
# Generic singleton incidence at a transverse spectral wall

The unique incident plane near a common spectral split survives the
change to affine frame coordinates. Constructibility then gives exactly
one incident plane on a dense principal open in the space of frames.
-/

noncomputable section

open Filter MvPolynomial
open scoped Topology Matrix

namespace QtSelection.LR.Horn

private abbrev Vectors (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n p q : ℕ}

private theorem matrixFlagKernel_eq_coordinate_comap (S : Finset (Fin n)) (T : Square n) :
    matrixFlagKernel S T = (flagCoordinateSubspace S).comap T.mulVecLin := by
  ext x
  rw [mem_matrixFlagKernel, Submodule.mem_comap, mem_flagCoordinateSubspace]
  rfl

private theorem comap_splitFlag_eq_coordinate {A : Square p} {B : Square q}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (e : Fin p ⊕ Fin q ≃ Fin n)
    (s : Finset (Fin n)) (T : (Vectors p × Vectors q) →L[ℂ] (Vectors p × Vectors q)) :
    (splitSpectralFlag hA hB e s).comap T.toLinearMap =
      (flagCoordinateSubspace s).comap
        ((splitSpectralFrame hA hB e).toContinuousLinearMap.comp T).toLinearMap := by
  rw [splitSpectralFlag_eq_comap_frame hA hB e s]
  rfl

/-- With left-first input ties and equality of the negative inertia
counts, the padded split index tuple has exactly one incident plane on
a nonempty principal open of the three matrix frame coordinates. -/
theorem exists_principal_open_unique_matrixFlagKernel_of_inertia_eq
    {AL BL : Square p} {AR BR : Square q}
    (hAL : AL.IsHermitian) (hBL : BL.IsHermitian) (hAR : AR.IsHermitian) (hBR : BR.IsHermitian)
    {α β γ : Fin n → ℝ} (hα : Antitone α) (hβ : Antitone β) (hγ : StrictAnti γ)
    (eA : SortedSpectralInterleaving α (sortedSpectrum hAL) (sortedSpectrum hAR))
    (eB : SortedSpectralInterleaving β (sortedSpectrum hBL) (sortedSpectrum hBR))
    (eC : SortedSpectralInterleaving γ (sortedSpectrum (hAL.add hBL)) (sortedSpectrum (hAR.add hBR)))
    (hTieA : ∀ i j, sortedSpectrum hAL i = sortedSpectrum hAR j → eA.index (.inl i) < eA.index (.inr j))
    (hTieB : ∀ i j, sortedSpectrum hBL i = sortedSpectrum hBR j → eB.index (.inl i) < eB.index (.inr j))
    (hDim : inertiaCount (-1) (sylvesterDifference_isHermitian hAL hAR) +
      inertiaCount (-1) (sylvesterDifference_isHermitian hBL hBR) =
      inertiaCount (-1) (sylvesterDifference_isHermitian (hAL.add hBL) (hAR.add hBR))) :
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧ ∀ x, eval x f ≠ 0 →
      ∃! W : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ W = p ∧
        ∀ j i, splitCoordinateFlagDimensions p j i ≤ Module.finrank ℂ
          ↥(W ⊓ matrixFlagKernel (splitCoordinateFlagSteps eA.index eB.index eC.index j i)
            (schubertFrameMatrix x j)) := by
  let Env := Vectors p × Vectors q
  let S := splitCoordinateFlagSteps eA.index eB.index eC.index
  let k := splitCoordinateFlagDimensions p
  let b : Fin 3 → Env ≃L[ℂ] (Fin n → ℂ) :=
    ![splitSpectralFrame hAL hAR eA.index, splitSpectralFrame hBL hBR eB.index,
      splitSpectralFrame (hAL.add hBL) (hAR.add hBR) eC.index]
  let plane (T : Fin 3 → Env →ₗ[ℂ] (Fin n → ℂ)) (W : Submodule ℂ Env) : Prop :=
    Module.finrank ℂ W = p ∧
      ∀ j i, k j i ≤ Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace (S j i)).comap (T j))
  let Q (T : Fin 3 → Env →ₗ[ℂ] (Fin n → ℂ)) : Prop := ∃! W, plane T W
  have hNear : ∀ᶠ T : Fin 3 → Env →L[ℂ] (Fin n → ℂ) in 𝓝 (fun j ↦ (b j).toContinuousLinearMap),
      Q (fun j ↦ (T j).toLinearMap) := by
    apply eventually_of_frameBlockPerturbations Q b
    filter_upwards [eventually_existsUnique_spectralFlagIncidence_of_inertia_eq hAL hBL hAR hBR
      hα hβ hγ eA eB eC hTieA hTieB hDim] with P hP
    let op (j : Fin 3) : Env →L[ℂ] Env := flagPerturbationOperator (![P.1.1, P.1.2, P.2] j)
    let T (j : Fin 3) := ((b j).toContinuousLinearMap.comp (op j)).toLinearMap
    change ∃! W, plane T W
    apply (existsUnique_congr fun W ↦ ?_).mp hP
    have h0 (i : Fin p) : (flagCoordinateSubspace (S 0 i)).comap (T 0) =
        (splitSpectralFlag hAL hAR eA.index (Finset.Ici (eA.index (.inl i)))).comap
          (flagPerturbationOperator P.1.1).toLinearMap :=
      (comap_splitFlag_eq_coordinate hAL hAR eA.index _ _).symm
    have h1 (i : Fin p) : (flagCoordinateSubspace (S 1 i)).comap (T 1) =
        (splitSpectralFlag hBL hBR eB.index (Finset.Ici (eB.index (.inl i)))).comap
          (flagPerturbationOperator P.1.2).toLinearMap :=
      (comap_splitFlag_eq_coordinate hBL hBR eB.index _ _).symm
    have h2 (i : Fin p) : (flagCoordinateSubspace (S 2 i)).comap (T 2) =
        (splitSpectralFlag (hAL.add hBL) (hAR.add hBR) eC.index
          (Finset.Iic (eC.index (.inl i)))).comap (flagPerturbationOperator P.2).toLinearMap :=
      (comap_splitFlag_eq_coordinate (hAL.add hBL) (hAR.add hBR) eC.index _ _).symm
    constructor
    · intro h
      refine ⟨h.1.trans finrank_euclideanSpace_fin, fun j i ↦ ?_⟩
      fin_cases j
      · change p-i.val ≤ Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace (S 0 i)).comap (T 0))
        rw [h0]
        exact h.2.1 i
      · change p-i.val ≤ Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace (S 1 i)).comap (T 1))
        rw [h1]
        exact h.2.2.1 i
      · change i.val+1 ≤ Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace (S 2 i)).comap (T 2))
        rw [h2]
        exact h.2.2.2 i
    · intro h
      refine ⟨h.1.trans finrank_euclideanSpace_fin.symm, ?_, ?_, ?_⟩
      · intro i
        have hStep := h.2 0 i
        rw [h0] at hStep
        exact hStep
      · intro i
        have hStep := h.2 1 i
        rw [h1] at hStep
        exact hStep
      · intro i
        have hStep := h.2 2 i
        rw [h2] at hStep
        exact hStep
  let M := Fin 3 × Fin n × Fin n → ℂ
  obtain ⟨x₀, hMatrix⟩ := exists_eventually_matrixCoordinateFrames_of_eventually Q (b 0) b hNear
  let e := (b 0).toLinearEquiv
  let E : Submodule ℂ Env ≃ Submodule ℂ (Fin n → ℂ) := (Submodule.orderIsoMapComap e).toEquiv
  have hMatrix' : ∀ᶠ x : M in 𝓝 x₀, ∃! W : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ W = p ∧
      ∀ a : Fin 3 × Fin p, k a.1 a.2 ≤ Module.finrank ℂ ↥(W ⊓ matrixFlagKernel (S a.1 a.2)
        (Matrix.of fun i j ↦ x (a.1, i, j))) := by
    filter_upwards [hMatrix] with x hx
    apply (E.existsUnique_congr fun W ↦ ?_).mp hx
    have hRank (P : Submodule ℂ Env) : Module.finrank ℂ P = Module.finrank ℂ (P.map e.toLinearMap) :=
      (Submodule.equivMapOfInjective e.toLinearMap e.injective P).finrank_eq
    have hStep (j : Fin 3) (i : Fin p) :
        Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace (S j i)).comap
          ((schubertFrameMatrix x j).mulVecLin.comp e.toLinearMap)) =
        Module.finrank ℂ ↥(W.map e.toLinearMap ⊓ matrixFlagKernel (S j i) (schubertFrameMatrix x j)) := by
      rw [hRank, matrixFlagKernel_eq_coordinate_comap, Submodule.comap_comp,
        ← Submodule.map_inf_eq_map_inf_comap]
    constructor
    · intro h
      refine ⟨(hRank W).symm.trans h.1, fun a ↦ ?_⟩
      change k a.1 a.2 ≤ Module.finrank ℂ ↥(W.map e.toLinearMap ⊓
        matrixFlagKernel (S a.1 a.2) (schubertFrameMatrix x a.1))
      rw [← hStep a.1 a.2]
      exact h.2 a.1 a.2
    · intro h
      refine ⟨(hRank W).trans h.1, fun j i ↦ ?_⟩
      rw [hStep j i]
      exact h.2 (j, i)
  obtain ⟨f, hf, h⟩ := exists_principal_open_unique_matrixFlagKernel_of_eventually Prod.fst
    (fun a : Fin 3 × Fin p ↦ S a.1 a.2) p (fun a ↦ k a.1 a.2) x₀ hMatrix'
  refine ⟨f, hf, fun x hx ↦ ?_⟩
  apply (existsUnique_congr fun W ↦ ?_).mp (h x hx)
  exact and_congr_right' ⟨fun h j i ↦ h (j, i), fun h a ↦ h a.1 a.2⟩

end QtSelection.LR.Horn
