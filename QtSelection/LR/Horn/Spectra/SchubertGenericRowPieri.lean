import QtSelection.LR.Horn.Spectra.SchubertContinuousOppositeFrames
import QtSelection.LR.Horn.Spectra.SchubertGenericUniqueness
import QtSelection.LR.Horn.Spectra.SchubertRowFrameSingleton

/-!
# Generic uniqueness in the horizontal Pieri case

The continuously chosen common basis keeps the normalized middle frame
near its reference value. The unique standard-coordinate plane then
gives uniqueness on an ordinary open neighborhood of three frames.
-/

noncomputable section

open Filter
open scoped Matrix Topology

namespace QtSelection.LR.Horn

private abbrev Vectors (n : ℕ) := Fin n → ℂ
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Parameters (n : ℕ) := (Fin 3 × Fin n × Fin n → ℂ)

variable {n p q d : ℕ}

private theorem matrixFlagKernel_eq_coordinate_comap (S : Finset (Fin n)) (M : Square n) :
    matrixFlagKernel S M = (flagCoordinateSubspace S).comap M.mulVecLin := by
  ext v
  rw [mem_matrixFlagKernel, Submodule.mem_comap, mem_flagCoordinateSubspace]
  rfl

private theorem finrank_comap_equivalence (e : Vectors n ≃ₗ[ℂ] Vectors n)
    (W : Submodule ℂ (Vectors n)) : Module.finrank ℂ (W.comap e.toLinearMap) = Module.finrank ℂ W := by
  rw [← LinearEquiv.finrank_map_eq e, Submodule.map_comap_eq_of_surjective e.surjective]

private theorem existsUnique_frames_of_existsUnique_normalized_frames
    (S : Fin 3 → Fin p → Finset (Fin n)) (k : Fin 3 → Fin p → ℕ)
    (M : Fin 3 → Square n) (L : Fin 3 → Vectors n →ₗ[ℂ] Vectors n) (e : Vectors n ≃ₗ[ℂ] Vectors n)
    (he : ∀ j i, (matrixFlagKernel (S j i) (M j)).comap e.toLinearMap = (flagCoordinateSubspace (S j i)).comap (L j))
    (hUnique : ∃! W : Submodule ℂ (Vectors n), Module.finrank ℂ W = p ∧
      ∀ j i, k j i ≤ Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace (S j i)).comap (L j))) :
    ∃! W : Submodule ℂ (Vectors n), Module.finrank ℂ W = p ∧
      ∀ j i, k j i ≤ Module.finrank ℂ ↥(W ⊓ matrixFlagKernel (S j i) (M j)) := by
  let P (W : Submodule ℂ (Vectors n)) : Prop := Module.finrank ℂ W = p ∧
      ∀ j i, k j i ≤ Module.finrank ℂ ↥(W ⊓ matrixFlagKernel (S j i) (M j))
  let Q (W : Submodule ℂ (Vectors n)) : Prop := Module.finrank ℂ W = p ∧
      ∀ j i, k j i ≤ Module.finrank ℂ ↥(W ⊓ (flagCoordinateSubspace (S j i)).comap (L j))
  have hBoth (W : Submodule ℂ (Vectors n)) : Q (W.comap e.toLinearMap) ↔ P W := by
    have hInf (j : Fin 3) (i : Fin p) : Module.finrank ℂ
        ↥(W.comap e.toLinearMap ⊓ (flagCoordinateSubspace (S j i)).comap (L j)) =
      Module.finrank ℂ ↥(W ⊓ matrixFlagKernel (S j i) (M j)) := by
      rw [← he j i, ← Submodule.comap_inf, finrank_comap_equivalence]
    simp only [P, Q, finrank_comap_equivalence e, hInf]
  obtain ⟨W, hW, hU⟩ := hUnique
  let X := W.map e.toLinearMap
  have hX : X.comap e.toLinearMap = W := Submodule.comap_map_eq_of_injective e.injective W
  have hXP : P X := (hBoth X).mp (hX.symm ▸ hW)
  refine ⟨X, hXP, ?_⟩
  intro V hV
  have hvw : V.comap e.toLinearMap = W := hU _ ((hBoth V).mpr hV)
  have heq : V.comap e.toLinearMap = X.comap e.toLinearMap := hvw.trans hX.symm
  simpa only [Submodule.map_comap_eq_of_surjective e.surjective] using
    congrArg (fun Y : Submodule ℂ (Vectors n) ↦ Y.map e.toLinearMap) heq

private theorem continuous_schubertFrameMatrix (j : Fin 3) :
    Continuous (fun x : Parameters n ↦ schubertFrameMatrix x j) :=
  continuous_matrix fun a b ↦ continuous_apply (j, a, b)

private theorem row_boundary_comap
    (eA eB eC : Fin p ⊕ Fin q ≃ Fin n) (A B C V : Square n) (hV : V.det ≠ 0)
    (hFrames : ∀ s ≤ n,
      (flagCoordinateSubspace (spectralPrefix n s)).comap C.mulVecLin =
        (flagCoordinateSubspace (spectralPrefix n s)).comap V⁻¹.mulVecLin ∧
      (flagCoordinateSubspace (spectralPrefix n s)ᶜ).comap A.mulVecLin =
        (flagCoordinateSubspace (spectralPrefix n s)ᶜ).comap V⁻¹.mulVecLin) :
    ∀ j i, (matrixFlagKernel (splitCoordinateFlagSteps eA eB eC j i) (![A,B,C] j)).comap V.mulVecLin =
      (flagCoordinateSubspace (splitCoordinateFlagSteps eA eB eC j i)).comap (![LinearMap.id,(B*V).mulVecLin,LinearMap.id] j) := by
  have hInv : V⁻¹.mulVecLin.comp V.mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hV), Matrix.mulVecLin_one]
  intro j i
  rw [matrixFlagKernel_eq_coordinate_comap]
  fin_cases j
  · let a := eA (.inl i)
    have hs : (spectralPrefix n a.val)ᶜ = Finset.Ici a := by
      ext k
      simp only [Finset.mem_compl, mem_spectralPrefix, not_lt, Finset.mem_Ici]
      rfl
    have h := (hFrames a.val a.isLt.le).2
    rw [hs] at h
    change ((flagCoordinateSubspace (Finset.Ici a)).comap A.mulVecLin).comap V.mulVecLin =
      (flagCoordinateSubspace (Finset.Ici a)).comap LinearMap.id
    rw [h, ← Submodule.comap_comp, hInv]
  · change ((flagCoordinateSubspace (Finset.Ici (eB (.inl i)))).comap B.mulVecLin).comap V.mulVecLin =
      (flagCoordinateSubspace (Finset.Ici (eB (.inl i)))).comap (B * V).mulVecLin
    rw [← Submodule.comap_comp, Matrix.mulVecLin_mul]
  · let c := eC (.inl i)
    have hs : spectralPrefix n (c.val + 1) = Finset.Iic c := by
      ext k
      simp only [mem_spectralPrefix, Nat.lt_succ_iff, Finset.mem_Iic]
      rfl
    have h := (hFrames (c.val+1) (Nat.succ_le_of_lt c.isLt)).1
    rw [hs] at h
    change ((flagCoordinateSubspace (Finset.Iic c)).comap C.mulVecLin).comap V.mulVecLin =
      (flagCoordinateSubspace (Finset.Iic c)).comap LinearMap.id
    rw [h, ← Submodule.comap_comp, hInv]

/-- The proper row Pieri incidences have exactly one plane on a nonempty
principal open set of triples of matrix frames. -/
theorem exists_principal_open_unique_row_pieri_incidence
    (eA eB eC : Fin p ⊕ Fin q ≃ Fin n) (hp : 0 < p)
    (hA : Monotone fun i ↦ eA (.inl i)) (hC : Monotone fun i ↦ eC (.inl i))
    (hB : ∀ i : Fin p, (eB (.inl i)).val = i.val + (if i.rev.val = 0 then d else 0))
    (hPos : ∀ i : Fin p, eA (.inl i) ≤ eC (.inl i))
    (hDisjoint : Pairwise fun i j : Fin p ↦ Disjoint
      (Finset.Icc (eA (.inl i)) (eC (.inl i))) (Finset.Icc (eA (.inl j)) (eC (.inl j))))
    (hSum : (∑ i : Fin p, ((eC (.inl i)).val - (eA (.inl i)).val)) = d) :
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      ∃! W : Submodule ℂ (Vectors n), Module.finrank ℂ W = p ∧
        ∀ j i, splitCoordinateFlagDimensions p j i ≤ Module.finrank ℂ
          ↥(W ⊓ matrixFlagKernel (splitCoordinateFlagSteps eA eB eC j i) (schubertFrameMatrix x j)) := by
  let U := schubertIntervalSupport (fun i ↦ eA (.inl i)) (fun i ↦ eC (.inl i))
  let t : Fin p := ⟨p - 1, by omega⟩
  let b := eB (.inl t)
  have hRev : t.rev.val = 0 := by rw [Fin.val_rev]; dsimp [t]; omega
  have hTail := hB t
  rw [hRev, ite_eq_left rfl] at hTail
  have hSize := card_schubertIntervalSupport_of_disjoint hPos hDisjoint
  change U.card = _ at hSize
  rw [hSum] at hSize
  have hU : U.card = b.val + 1 := by
    change b.val = t.val + d at hTail
    have ht : t.val = p - 1 := rfl
    omega
  let ref := rowReferenceFrame U b hU
  let x₀ : Parameters n := fun u ↦ (![1, ref, 1] : Fin 3 → Square n) u.1 u.2.1 u.2.2
  let AC (x : Parameters n) : Square n × Square n := (schubertFrameMatrix x 0, schubertFrameMatrix x 2)
  have hAC0 : AC x₀ = (1, 1) := rfl
  have hMiddle0 : schubertFrameMatrix x₀ 1 = ref := rfl
  have hAC : Continuous AC := (continuous_schubertFrameMatrix 0).prodMk (continuous_schubertFrameMatrix 2)
  have hACt : Tendsto AC (𝓝 x₀) (𝓝 (1, 1)) := by rw [← hAC0]; exact hAC.continuousAt
  obtain ⟨V, hV0, hVcont, hFrames⟩ := exists_continuousAt_commonMatrixColumns_nhds_one n
  let Q (x : Parameters n) := schubertFrameMatrix x 1 * V (AC x)
  have hQ0 : Q x₀ = ref := by change schubertFrameMatrix x₀ 1 * V (AC x₀) = _; rw [hMiddle0, hAC0, hV0, Matrix.mul_one]
  have hQ : Tendsto Q (𝓝 x₀) (𝓝 ref) := by
    rw [← hQ0]
    have hVC : ContinuousAt (fun x ↦ V (AC x)) x₀ := by rw [← hAC0] at hVcont; exact hVcont.comp hAC.continuousAt
    exact (continuous_schubertFrameMatrix 1).continuousAt.mul hVC
  have hStd := eventually_existsUnique_standard_row_incidence eA eB eC hp hA hC hB hPos hDisjoint hSum t hU
  have hNear : ∀ᶠ x in 𝓝 x₀, ∃! W : Submodule ℂ (Vectors n), Module.finrank ℂ W = p ∧
      ∀ j i, splitCoordinateFlagDimensions p j i ≤ Module.finrank ℂ
        ↥(W ⊓ matrixFlagKernel (splitCoordinateFlagSteps eA eB eC j i) (schubertFrameMatrix x j)) := by
    filter_upwards [hACt.eventually hFrames, hQ.eventually hStd] with x hx hu
    have hFrame : ![schubertFrameMatrix x 0, schubertFrameMatrix x 1, schubertFrameMatrix x 2] = schubertFrameMatrix x := by
      funext j
      fin_cases j <;> rfl
    let e := LinearEquiv.ofInjectiveEndo (V (AC x)).mulVecLin (Matrix.mulVec_injective_of_det_ne_zero hx.1)
    apply existsUnique_frames_of_existsUnique_normalized_frames _ _ (schubertFrameMatrix x)
      ![LinearMap.id, (Q x).mulVecLin, LinearMap.id] e _ hu
    have he := row_boundary_comap eA eB eC (schubertFrameMatrix x 0) (schubertFrameMatrix x 1)
      (schubertFrameMatrix x 2) (V (AC x)) hx.1 hx.2
    rw [hFrame] at he
    exact he
  have h := exists_principal_open_unique_matrixFlagKernel_of_eventually
    (fun j : Fin 3 × Fin p ↦ j.1) (fun j ↦ splitCoordinateFlagSteps eA eB eC j.1 j.2) p
    (fun j ↦ splitCoordinateFlagDimensions p j.1 j.2) x₀ ?_
  · obtain ⟨f, hf, hUQ⟩ := h
    refine ⟨f, hf, fun x hx ↦ ?_⟩
    obtain ⟨W, ⟨hW, hI⟩, hEq⟩ := hUQ x hx
    refine ⟨W, ⟨hW, fun j i ↦ hI (j, i)⟩, ?_⟩
    rintro W' ⟨hW', hI'⟩
    exact hEq W' ⟨hW', fun j ↦ hI' j.1 j.2⟩
  · filter_upwards [hNear] with x hx
    obtain ⟨W, ⟨hW, hI⟩, hEq⟩ := hx
    refine ⟨W, ⟨hW, fun j ↦ hI j.1 j.2⟩, ?_⟩
    rintro W' ⟨hW', hI'⟩
    exact hEq W' ⟨hW', fun j i ↦ hI' (j, i)⟩

end QtSelection.LR.Horn
