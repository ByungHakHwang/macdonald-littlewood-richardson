import QtSelection.LR.Horn.Spectra.GeometricHornIndices

/-!
# Generic emptiness of a failed universal Schubert incidence

A single empty fibre gives an open set of empty fibres by compactness.
Constructibility then gives emptiness on a principal nonvanishing locus.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace QtSelection.LR.Horn

variable {ι τ : Type*} {n p q : ℕ}

/-- A missing incidence at one matrix parameter forces generic emptiness. -/
theorem exists_principal_open_empty_matrixFlagKernel [Finite ι] [Finite τ]
    (frame : ι → τ) (S : ι → Finset (Fin n)) (r : ℕ) (k : ι → ℕ)
    (x₀ : (τ × Fin n × Fin n) → ℂ)
    (hEmpty : ¬ ∃ W : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ W = r ∧
      ∀ i, k i ≤ Module.finrank ℂ
        ↥(W ⊓ matrixFlagKernel (S i) (Matrix.of fun a b ↦ x₀ (frame i, a, b)))) :
    ∃ f : MvPolynomial (τ × Fin n × Fin n) ℂ, f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      ¬ ∃ W : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ W = r ∧
        ∀ i, k i ≤ Module.finrank ℂ
          ↥(W ⊓ matrixFlagKernel (S i) (Matrix.of fun a b ↦ x (frame i, a, b))) := by
  let X := τ × Fin n × Fin n → ℂ
  let M (i : ι) (x : X) := Matrix.of fun a b ↦ x (frame i, a, b)
  let P (x : X) : Prop := ∃ W : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ W = r ∧
    ∀ i, k i ≤ Module.finrank ℂ ↥(W ⊓ matrixFlagKernel (S i) (M i x))
  obtain ⟨I, hI⟩ := exists_schubertIncidence_ideal frame S r k
  obtain ⟨C, hC, hProjection⟩ := exists_pointToPoint_constructible_projection I
  have hMem (x : X) : MvPolynomial.pointToPoint (k := ℂ) (K := ℂ) x ∈ C ↔ P x :=
    (hProjection x).trans (hI x).symm
  have hClosed : IsClosed {x | P x} := isClosed_exists_plane_finrank_inf_matrixFlagKernel S M
    (fun i ↦ continuous_matrix fun a b ↦ continuous_apply (frame i, a, b)) r k
  obtain ⟨f, hf, hCases⟩ := exists_const_nonvanishingLocus_of_isConstructible hC
  refine ⟨f, hf, ?_⟩
  rcases hCases with hYes | hNo
  · have hO : {x | P x}ᶜ ∈ 𝓝 x₀ := hClosed.isOpen_compl.mem_nhds hEmpty
    obtain ⟨x, hx, hxO⟩ := (dense_eval_ne_zero hf).inter_nhds_nonempty hO
    exact (hxO ((hMem x).mp (hYes x hx))).elim
  · exact fun x hx hP ↦ hNo x hx ((hMem x).mpr hP)

/-- Failure of a geometric Horn test gives no incident plane on a
nonempty principal open set of triples of matrix frames. -/
theorem exists_principal_open_empty_geometricHornIndices
    (eA eB eC : Fin p ⊕ Fin q ≃ Fin n) (hp : 0 < p) (hq : 0 < q)
    (hA : StrictMono fun i ↦ eA (.inl i)) (hB : StrictMono fun i ↦ eB (.inl i))
    (hC : StrictMono fun i ↦ eC (.inl i))
    (hFalse : ¬ GeometricHornIndices (selectedSpectralSlots eA) (selectedSpectralSlots eB) (selectedSpectralSlots eC)) :
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      ¬ ∃ W : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ W = p ∧
        ∀ j i, splitCoordinateFlagDimensions p j i ≤ Module.finrank ℂ
          ↥(W ⊓ matrixFlagKernel (splitCoordinateFlagSteps eA eB eC j i) (Matrix.of fun a b ↦ x (j, a, b))) := by
  let S := splitCoordinateFlagSteps eA eB eC
  let k := splitCoordinateFlagDimensions p
  have hMissing : ∃ T : Fin 3 → (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ), ¬ CoordinateFlagIncidence p S k T := by
    by_contra! hAll
    exact hFalse ⟨p, q, eA, eB, eC, hp, hq, hA, hB, hC, rfl, rfl, rfl, hAll⟩
  obtain ⟨T, hT⟩ := hMissing
  let x₀ : Fin 3 × Fin n × Fin n → ℂ := fun u ↦ Matrix.toLin'.symm (T u.1) u.2.1 u.2.2
  have hM (j : Fin 3) : (Matrix.of fun a b ↦ x₀ (j, a, b)).mulVecLin = T j := by
    rw [← Matrix.toLin'_apply']
    exact LinearEquiv.apply_symm_apply Matrix.toLin' (T j)
  have hEmpty : ¬ ∃ W : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ W = p ∧
      ∀ u : Fin 3 × Fin p, k u.1 u.2 ≤ Module.finrank ℂ
        ↥(W ⊓ matrixFlagKernel (S u.1 u.2) (Matrix.of fun a b ↦ x₀ (u.1, a, b))) := by
    rintro ⟨W, hW, hInc⟩
    apply hT
    refine ⟨W, hW, fun j i ↦ ?_⟩
    have hEq : matrixFlagKernel (S j i) (Matrix.of fun a b ↦ x₀ (j, a, b)) = (flagCoordinateSubspace (S j i)).comap (T j) := by
      rw [← hM j]
      ext v
      rw [mem_matrixFlagKernel, Submodule.mem_comap, mem_flagCoordinateSubspace]
      rfl
    have h := hInc (j, i)
    change k j i ≤ Module.finrank ℂ
      ↥(W ⊓ matrixFlagKernel (S j i) (Matrix.of fun a b ↦ x₀ (j, a, b))) at h
    change k j i ≤ Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace (S j i)).comap (T j))
    rw [← hEq]
    exact h
  obtain ⟨f, hf, hNo⟩ := exists_principal_open_empty_matrixFlagKernel
    (fun u : Fin 3 × Fin p ↦ u.1) (fun u ↦ S u.1 u.2) p (fun u ↦ k u.1 u.2) x₀ hEmpty
  refine ⟨f, hf, fun x hx ↦ ?_⟩
  rintro ⟨W, hW, hI⟩
  exact hNo x hx ⟨W, hW, fun u ↦ hI u.1 u.2⟩

end QtSelection.LR.Horn
