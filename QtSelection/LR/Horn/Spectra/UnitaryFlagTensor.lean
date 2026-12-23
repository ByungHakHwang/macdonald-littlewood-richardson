import QtSelection.LR.Horn.Spectra.PluckerTensorAction
import QtSelection.LR.Horn.Spectra.SquarePrefixQR

/-!
# Plücker tensors of complete unitary flags

A complete unitary frame supplies every flag step as a prefix. Square
Gram–Schmidt yields another compatible complete flag after a matrix acts,
with the right triangular factors accounting for one common scalar.
-/

noncomputable section

open Matrix
open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev UGroup (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ} {ι : Type*}

/-- A prefix of a unitary frame at the indicated step of a flag. -/
def unitaryFlagPrefix (D : ι → UGroup (n + 1)) (p : ι × Fin n) :
    Matrix (Fin (n + 1)) (Fin (p.2.val + 1)) ℂ :=
  flagPrefixFrame (Nat.succ_le_succ p.2.isLt.le) (D p.1)

theorem unitaryFlagPrefix_conjTranspose_mul (D : ι → UGroup (n + 1)) (p : ι × Fin n) :
    (unitaryFlagPrefix D p)ᴴ * unitaryFlagPrefix D p = 1 :=
  flagPrefixFrame_conjTranspose_mul _ _

variable [Fintype ι]

/-- The tensor of repeated Plücker vectors for complete unitary flags. -/
def unitaryFlagTensor (D : ι → UGroup (n + 1)) (N : ι × Fin n → ℕ) :
    PluckerTensorIndex (Fin (n + 1)) (fun p : ι × Fin n ↦ p.2.val + 1) N → ℂ :=
  pluckerTensorCoordinate (unitaryFlagPrefix D) N

theorem unitaryFlagTensor_normSq [DecidableEq ι]
    (D : ι → UGroup (n + 1)) (N : ι × Fin n → ℕ) :
    (∑ x, ‖unitaryFlagTensor D N x‖ ^ 2) = 1 := by
  rw [unitaryFlagTensor, sum_sq_pluckerTensorCoordinate]
  simp [unitaryFlagPrefix_conjTranspose_mul]

/-- The normalized flag tensor depends continuously on its complete unitary frames. -/
theorem continuous_unitaryFlagTensor (N : ι × Fin n → ℕ) :
    Continuous (fun D : ι → UGroup (n + 1) ↦ unitaryFlagTensor D N) := by
  apply continuous_pi
  intro x
  unfold unitaryFlagTensor pluckerTensorCoordinate
  refine continuous_finsetProd _ fun p _ ↦ Continuous.matrix_det ?_
  apply continuous_matrix
  intro i j
  simp only [unitaryFlagPrefix, flagPrefixFrame, Matrix.submatrix_apply, id_eq]
  have hFrame : Continuous (fun D : ι → UGroup (n + 1) ↦ (D p.1.1 : Square (n + 1))) :=
    continuous_subtype_val.comp (continuous_apply p.1.1)
  exact ((continuous_apply _).comp (continuous_apply _)).comp hFrame

/-- The action on a complete-flag tensor gives a scalar multiple of
another complete unitary flag tensor. -/
theorem exists_unitaryFlagTensor_smul_of_mulVec [DecidableEq ι]
    (D : ι → UGroup (n + 1)) (N : ι × Fin n → ℕ) (G : Square (n + 1)) :
    ∃ c : ℂ, ∃ E : ι → UGroup (n + 1),
      pluckerTensorMatrix (fun p : ι × Fin n ↦ p.2.val + 1) N G *ᵥ unitaryFlagTensor D N =
        c • unitaryFlagTensor E N := by
  choose E R hR hF using fun s ↦ exists_unitary_mul_upperTriangular (G * (D s : Square (n + 1)))
  let castPrefix (p : ι × Fin n) : Fin (p.2.val + 1) → Fin (n + 1) :=
    Fin.castLE (Nat.succ_le_succ p.2.isLt.le)
  let R' (p : ι × Fin n) := (R p.1).submatrix (castPrefix p) (castPrefix p)
  refine ⟨∏ p : Σ s, Fin (N s), (R' p.1).det, E, ?_⟩
  have hPrefix (p : ι × Fin n) : G * unitaryFlagPrefix D p = unitaryFlagPrefix E p * R' p := by
    let h := Nat.succ_le_succ p.2.isLt.le
    have hM : G * unitaryFlagPrefix D p =
        flagPrefixFrame h (G * (D p.1 : Square (n + 1))) :=
      (flagPrefixFrame_mul_left h G _).symm
    rw [hM, hF p.1]
    exact flagPrefixFrame_mul_right h _ _ (hR p.1)
  unfold unitaryFlagTensor
  rw [pluckerTensorMatrix_mulVec]
  simp_rw [hPrefix]
  funext x
  simp only [pluckerTensorCoordinate, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.submatrix_id_id, Matrix.det_mul,
    mul_comm]

end QtSelection.LR.Horn
