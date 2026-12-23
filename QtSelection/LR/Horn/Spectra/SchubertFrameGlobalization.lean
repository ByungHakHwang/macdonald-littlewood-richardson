import QtSelection.LR.Horn.Spectra.SchubertIncidenceMatrix
import QtSelection.LR.Horn.Spectra.SchubertLocalMatrixIncidence

/-!
# Universal complex flag incidence in linear frames

Existence on a nonempty open set of three matrices extends to all
linear frames. In particular it suffices to use invertible frames and
their complete flags.
-/

noncomputable section

open Set

namespace QtSelection.LR.Horn

private abbrev Vectors (n : ℕ) := Fin n → ℂ
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n r : ℕ}

private theorem matrixFlagKernel_eq_comap (S : Finset (Fin n)) (F : Square n) :
    matrixFlagKernel S F = (flagCoordinateSubspace S).comap F.mulVecLin := by
  ext x
  rw [mem_matrixFlagKernel, Submodule.mem_comap, mem_flagCoordinateSubspace]
  rfl

/-- A nonempty ordinary open set of matrix frames with incidence gives
incidence for all linear frames. -/
theorem coordinateFlagIncidence_of_open_matrix {p : ℕ} (r : ℕ)
    (S : Fin 3 → Fin p → Finset (Fin n)) (k : Fin 3 → Fin p → ℕ)
    {O : Set (Fin 3 × Fin n × Fin n → ℂ)} (hO : IsOpen O) (hNonempty : O.Nonempty)
    (hInc : ∀ x ∈ O, CoordinateFlagIncidence r S k (fun j ↦ (schubertFrameMatrix x j).mulVecLin))
    (T : Fin 3 → Vectors n →ₗ[ℂ] Vectors n) : CoordinateFlagIncidence r S k T := by
  have hMatrix := forall_exists_plane_finrank_inf_matrixFlagKernel_of_interior
    (fun i : Fin 3 × Fin p ↦ i.1) (fun i ↦ S i.1 i.2) r (fun i ↦ k i.1 i.2)
    hO hNonempty (by
      intro x hx
      obtain ⟨W, hW, hFlag⟩ := hInc x hx
      refine ⟨W, hW, fun i ↦ ?_⟩
      rw [matrixFlagKernel_eq_comap]
      exact hFlag i.1 i.2)
  let x : (Fin 3 × Fin n × Fin n) → ℂ := fun a ↦ Matrix.toLin'.symm (T a.1) a.2.1 a.2.2
  obtain ⟨W, hW, hFlag⟩ := hMatrix x
  refine ⟨W, hW, fun j i ↦ ?_⟩
  have h := hFlag (j, i)
  rw [matrixFlagKernel_eq_comap] at h
  have hM : (schubertFrameMatrix x j).mulVecLin = T j := by
    rw [← Matrix.toLin'_apply']
    change Matrix.toLin' (Matrix.toLin'.symm (T j)) = _
    exact LinearEquiv.apply_symm_apply Matrix.toLin' (T j)
  change k j i ≤ Module.finrank ℂ
    ↥(W ⊓ (flagCoordinateSubspace (S j i)).comap (schubertFrameMatrix x j).mulVecLin) at h
  rw [hM] at h
  exact h

/-- Universal incidence in complete flags implies incidence even for
singular inverse frames, since invertible frames form an open set. -/
theorem coordinateFlagIncidence_of_all_linearEquiv {p : ℕ} (r : ℕ)
    (S : Fin 3 → Fin p → Finset (Fin n)) (k : Fin 3 → Fin p → ℕ)
    (hEquiv : ∀ e : Fin 3 → Vectors n ≃ₗ[ℂ] Vectors n,
      CoordinateFlagIncidence r S k (fun j ↦ (e j).toLinearMap))
    (T : Fin 3 → Vectors n →ₗ[ℂ] Vectors n) : CoordinateFlagIncidence r S k T := by
  let O : Set (Fin 3 × Fin n × Fin n → ℂ) := {x | ∀ j, (schubertFrameMatrix x j).det ≠ 0}
  have hOpen : IsOpen O := by
    have hEq : O = ⋂ j : Fin 3, {x | (schubertFrameMatrix x j).det ≠ 0} := by ext x; simp [O]
    rw [hEq]
    apply isOpen_iInter_of_finite
    intro j
    have hC : Continuous (fun x : Fin 3 × Fin n × Fin n → ℂ ↦ schubertFrameMatrix x j) :=
      continuous_matrix (fun a b ↦ continuous_apply (j, a, b))
    exact isOpen_ne_fun hC.matrix_det continuous_const
  have hNonempty : O.Nonempty := by
    let idFrames : (Fin 3 × Fin n × Fin n) → ℂ := fun a ↦ (1 : Square n) a.2.1 a.2.2
    refine ⟨idFrames, fun j ↦ ?_⟩
    change (1 : Square n).det ≠ 0
    simp
  apply coordinateFlagIncidence_of_open_matrix r S k hOpen hNonempty _ T
  intro x hx
  let e (j : Fin 3) := LinearEquiv.ofInjectiveEndo (schubertFrameMatrix x j).mulVecLin
    (Matrix.mulVec_injective_of_det_ne_zero (hx j))
  exact hEquiv e

end QtSelection.LR.Horn
