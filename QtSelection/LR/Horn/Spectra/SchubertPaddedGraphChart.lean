import QtSelection.LR.Horn.Spectra.SchubertGraphAction
import QtSelection.LR.Horn.Spectra.SchubertGraphChart
import QtSelection.LR.Horn.Spectra.SchubertSemidefiniteTransversality
import QtSelection.LR.Horn.Spectra.SpectralInterleavingTies

/-!
# Local Schubert incidence at a padded spectral wall

The input flag tangents include zero Sylvester directions when the left
positions precede tied right positions. At negative inertia equality the
three graph conditions are transverse even when the input spectra have
repeated zeros.
-/

noncomputable section

open Filter
open scoped Topology

namespace QtSelection.LR.Horn

private abbrev Vectors (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n p q : ℕ} {A : Square p} {B : Square q}

private theorem sortedSpectrum_left_lt_right_iff (hA : A.IsHermitian) (hB : B.IsHermitian)
    {g : Fin n → ℝ} (hg : Antitone g)
    (e : SortedSpectralInterleaving g (sortedSpectrum hA) (sortedSpectrum hB))
    (hTie : ∀ i j, sortedSpectrum hA i = sortedSpectrum hB j → e.index (.inl i) < e.index (.inr j))
    (i : Fin p) (j : Fin q) :
    sortedSpectrum hA i < sortedSpectrum hB j ↔ e.index (.inr j) < e.index (.inl i) := by
  constructor
  · intro h
    by_contra! hle
    have hGe := hg hle
    rw [← congrFun e.left_eq i, ← congrFun e.right_eq j] at hGe
    exact h.not_ge hGe
  · intro h
    have hle := hg h.le
    rw [← congrFun e.left_eq i, ← congrFun e.right_eq j] at hle
    exact lt_of_le_of_ne hle fun he ↦ h.not_gt (hTie i j he)

/-- With left-first tie breaking, the complete input tail incidence chart
allows precisely the nonnegative Sylvester directions. -/
theorem mem_nonnegativeSylvester_iff_tailFlag (hA : A.IsHermitian) (hB : B.IsHermitian)
    {g : Fin n → ℝ} (hg : Antitone g)
    (e : SortedSpectralInterleaving g (sortedSpectrum hA) (sortedSpectrum hB))
    (hTie : ∀ i j, sortedSpectrum hA i = sortedSpectrum hB j → e.index (.inl i) < e.index (.inr j))
    (x : Vectors (p*q)) :
    x ∈ nonnegativeSpectralSubspace (sylvesterDifference_isHermitian hA hB) ↔
      ∀ a : Fin p,
        Module.finrank ℂ (splitSpectralFlagLeft hA e.index (Finset.Ici (e.index (.inl a)))) ≤
          Module.finrank ℂ ↥((tangentRect x).toEuclideanLin.graph ⊓
            splitSpectralFlag hA hB e.index (Finset.Ici (e.index (.inl a)))) := by
  rw [nonnegativeSpectralSubspace, mem_sylvesterSpectralSubspace_iff]
  simp only [not_le, sub_neg, finrank_le_graph_inf_splitSpectralFlag_iff, Finset.mem_Ici,
    sortedEigenbasis_repr_tangentRect]
  have hCmp (i : Fin p) (j : Fin q) :
      hA.eigenvalues (spectrumIndex p i) < hB.eigenvalues (spectrumIndex q j) ↔
        e.index (.inr j) < e.index (.inl i) := by
    simpa only [sortedSpectrum_eq_comp, Function.comp_apply] using
      sortedSpectrum_left_lt_right_iff hA hB hg e hTie i j
  constructor
  · intro h a i j hai hja
    exact h _ _ ((hCmp i j).mpr (hja.trans_le hai))
  · intro h i j hlt
    obtain ⟨i', rfl⟩ := (spectrumIndex p).surjective i
    obtain ⟨j', rfl⟩ := (spectrumIndex q).surjective j
    exact h i' i' j' le_rfl ((hCmp i' j').mp hlt)

private def tangentOperatorEquiv (p q : ℕ) :
    Vectors (p*q) ≃L[ℂ] (Vectors p →L[ℂ] Vectors q) :=
  (((LinearEquiv.ofBijective (tangentRect (p := p) (q := q))
    ⟨tangentRect_injective, tangentRect_surjective⟩).trans Matrix.toEuclideanLin).trans
      LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

/-- For any reducing split at negative inertia equality, score the input
flags by left-first ties and the simple output flag by its distinct order.
Every sufficiently small perturbation of these flags then has an incident
plane of the same dimension as the selected block. -/
theorem eventually_exists_spectralFlagIncidence_of_inertia_eq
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
    let D := FlagPerturbation (Vectors p) (Vectors q)
    let sA (i : Fin p) := Finset.Ici (eA.index (.inl i))
    let sB (i : Fin p) := Finset.Ici (eB.index (.inl i))
    let sC (i : Fin p) := Finset.Iic (eC.index (.inl i))
    ∀ᶠ P : (D × D) × D in 𝓝 0,
      ∃ X : Submodule ℂ (Vectors p × Vectors q), Module.finrank ℂ X = p ∧
        (∀ i, Module.finrank ℂ (splitSpectralFlagLeft hAL eA.index (sA i)) ≤
          Module.finrank ℂ ↥(X ⊓ (splitSpectralFlag hAL hAR eA.index (sA i)).comap
            (flagPerturbationOperator P.1.1).toLinearMap)) ∧
        (∀ i, Module.finrank ℂ (splitSpectralFlagLeft hBL eB.index (sB i)) ≤
          Module.finrank ℂ ↥(X ⊓ (splitSpectralFlag hBL hBR eB.index (sB i)).comap
            (flagPerturbationOperator P.1.2).toLinearMap)) ∧
        (∀ i, Module.finrank ℂ (splitSpectralFlagLeft (hAL.add hBL) eC.index (sC i)) ≤
          Module.finrank ℂ ↥(X ⊓ (splitSpectralFlag (hAL.add hBL) (hAR.add hBR) eC.index (sC i)).comap
            (flagPerturbationOperator P.2).toLinearMap)) := by
  let hL := sylvesterDifference_isHermitian hAL hAR
  let hM := sylvesterDifference_isHermitian hBL hBR
  let hN := sylvesterDifference_isHermitian (hAL.add hBL) (hAR.add hBR)
  let U := nonnegativeSpectralSubspace hL
  let V := nonnegativeSpectralSubspace hM
  let W := signedSpectralSubspace (-1) hN
  have hKer : (U ⊓ V) ⊓ W = ⊥ := by
    unfold W
    rw [signedSpectralSubspace_congr_matrix (-1) (sylvesterDifference_add AL BL AR BR)
      hN (hL.add hM)]
    exact nonnegativeSpectralSubspace_inf_negative_add_eq_bot hL hM
  have hSurj : Function.Surjective (schubertQuotientTangent U V W) :=
    surjective_schubertQuotientTangent_sylvester_nonnegative hAL hBL hAR hBR hDim
  have hNear := eventually_exists_plane_of_transverse_graph_incidence U V W hSurj hKer
    (tangentOperatorEquiv p q)
    (fun i ↦ splitSpectralFlag hAL hAR eA.index (Finset.Ici (eA.index (.inl i))))
    (fun i ↦ splitSpectralFlag hBL hBR eB.index (Finset.Ici (eB.index (.inl i))))
    (fun i ↦ splitSpectralFlag (hAL.add hBL) (hAR.add hBR) eC.index (Finset.Iic (eC.index (.inl i))))
    (fun i ↦ Module.finrank ℂ (splitSpectralFlagLeft hAL eA.index (Finset.Ici (eA.index (.inl i)))))
    (fun i ↦ Module.finrank ℂ (splitSpectralFlagLeft hBL eB.index (Finset.Ici (eB.index (.inl i)))))
    (fun i ↦ Module.finrank ℂ (splitSpectralFlagLeft (hAL.add hBL) eC.index (Finset.Iic (eC.index (.inl i)))))
    (fun u ↦ (mem_nonnegativeSylvester_iff_tailFlag hAL hAR hα eA hTieA u.val).mp u.property)
    (fun v ↦ (mem_nonnegativeSylvester_iff_tailFlag hBL hBR hβ eB hTieB v.val).mp v.property)
    (fun w ↦ (mem_negativeSylvester_iff_headFlag (hAL.add hBL) (hAR.add hBR) eC.index
      hγ eC.left_eq eC.right_eq w.val).mp w.property)
  simpa only [finrank_euclideanSpace_fin] using hNear

end QtSelection.LR.Horn
