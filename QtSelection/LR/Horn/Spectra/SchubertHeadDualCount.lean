import QtSelection.LR.Horn.Spectra.SchubertHeadFiberDuality
import QtSelection.LR.Horn.Spectra.SchubertHeadIntersectionNumbers
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Generic cardinality under duality of head flags

Dual inverse matrices reach every invertible matrix and vary continuously.
The exact fibre bijection therefore identifies the two generic counts.
-/

noncomputable section

open Filter Set
open scoped Matrix Topology

namespace QtSelection.LR.Horn

variable {n p : ℕ} {ρ : Type*} [Fintype ρ]

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Params (ρ : Type*) (n : ℕ) := ρ × Fin n × Fin n → ℂ

private abbrev reversalMatrix (n : ℕ) : Square n := (Fin.revPerm : Equiv.Perm (Fin n)).permMatrix ℂ

private theorem reversalMatrix_mul (A : Square n) : reversalMatrix n * A = A.submatrix Fin.rev id := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  change (reversalMatrix n * A) *ᵥ x = A.submatrix Fin.rev id *ᵥ x
  rw [← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
  rfl

private theorem reversalMatrix_sq : reversalMatrix n * reversalMatrix n = 1 := by
  have he : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := Equiv.ext Fin.rev_rev
  rw [← Matrix.permMatrix_mul, he, Matrix.permMatrix_one]

private theorem reversalMatrix_det_ne_zero : (reversalMatrix n).det ≠ 0 :=
  (Matrix.isUnit_det_of_right_inverse (reversalMatrix_sq (n := n))).ne_zero

private theorem adjInv_det_ne_zero (A : Square n) (hA : A.det ≠ 0) : A⁻¹ᴴ.det ≠ 0 := by
  rw [Matrix.det_conjTranspose]
  exact star_ne_zero.mpr ((Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hA)).ne_zero)

private theorem exists_dualHeadFrameMatrix_eq (G : Square n) (hG : G.det ≠ 0) :
    ∃ B : Square n, B.det ≠ 0 ∧ dualHeadFrameMatrix B = G := by
  let H := reversalMatrix n * G
  have hH : H.det ≠ 0 := by
    rw [show H = reversalMatrix n * G from rfl, Matrix.det_mul]
    exact mul_ne_zero reversalMatrix_det_ne_zero hG
  refine ⟨H⁻¹ᴴ, adjInv_det_ne_zero H hH, ?_⟩
  have hInv : H⁻¹ᴴ⁻¹ᴴ = H := by
    rw [← Matrix.conjTranspose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv H (isUnit_iff_ne_zero.mpr hH),
      Matrix.conjTranspose_conjTranspose]
  rw [dualHeadFrameMatrix, hInv, ← reversalMatrix_mul, show H = reversalMatrix n * G from rfl,
    ← Matrix.mul_assoc, reversalMatrix_sq, Matrix.one_mul]

private theorem continuousAt_dualHeadFrameMatrix (M : Square n) (hM : M.det ≠ 0) :
    ContinuousAt dualHeadFrameMatrix M := by
  have hm : ContinuousAt Inv.inv M := continuousAt_matrix_inv M (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hM)
  have h : Continuous fun A : Square n ↦ Aᴴ.submatrix Fin.rev id :=
    continuous_id.matrix_conjTranspose.matrix_submatrix Fin.rev id
  exact ContinuousAt.comp' (f := (Inv.inv : Square n → Square n)) (g := fun A ↦ Aᴴ.submatrix Fin.rev id)
    h.continuousAt hm

omit [Fintype ρ] in
private theorem continuousAt_dualHeadFrameParameters (x : Params ρ n) (hF : ∀ j, (parameterFrameMatrix x j).det ≠ 0) :
    ContinuousAt dualHeadFrameParameters x := by
  apply continuousAt_pi.mpr
  rintro ⟨j,i,k⟩
  have h := continuous_matrix (fun i k ↦ continuous_apply (j,i,k) : ∀ i k, Continuous (fun x : Params ρ n ↦ x (j,i,k)))
  have hD : ContinuousAt (fun z : Params ρ n ↦ dualHeadFrameMatrix (parameterFrameMatrix z j)) x :=
    ContinuousAt.comp' (f := fun z : Params ρ n ↦ parameterFrameMatrix z j) (g := dualHeadFrameMatrix)
      (continuousAt_dualHeadFrameMatrix _ (hF j)) h.continuousAt
  exact ((continuous_apply k).comp (continuous_apply i)).continuousAt.comp' hD

/-- Orthogonal complementation preserves the generic count, including
finite counts in negative expected dimension. -/
theorem headFlagIntersectionNumber_reflectedComplement (K : ρ → Finset (Fin n))
    (hK : ∀ j, (K j).card = p) (hp : p ≤ n)
    (hD : p*(n-p) + ∑ j, (pi (K j)).card ≤ Fintype.card ρ * (p*(n-p)))
    (hD' : (n-p)*(n-(n-p)) + ∑ j, (pi (reflectedComplement (K j))).card ≤
      Fintype.card ρ * ((n-p)*(n-(n-p)))) :
    headFlagIntersectionNumber K hK hp hD =
      headFlagIntersectionNumber (fun j ↦ reflectedComplement (K j))
        (fun j ↦ by simp [hK]) (Nat.sub_le _ _) hD' := by
  obtain ⟨f, hf, hF⟩ := exists_card_eq_headFlagIntersectionNumber K hK hp hD
  let K' := fun j ↦ reflectedComplement (K j)
  obtain ⟨g, hg, hG⟩ := exists_card_eq_headFlagIntersectionNumber K' (fun j ↦ by simp [K', hK]) (Nat.sub_le _ _) hD'
  obtain ⟨y, hy⟩ := (dense_eval_ne_zero hg).nonempty
  have hY := (hG y hy).1
  choose B hB hEq using fun j : ρ ↦ exists_dualHeadFrameMatrix_eq (parameterFrameMatrix y j) (hY j)
  let x : Params ρ n := fun (j,i,k) ↦ B j i k
  have hX : ∀ j, (parameterFrameMatrix x j).det ≠ 0 := hB
  have hXY : dualHeadFrameParameters x = y := by
    funext z
    rcases z with ⟨j,i,k⟩
    exact congrFun (congrFun (hEq j) i) k
  have hC := MvPolynomial.continuous_eval (p := g)
  have hGAt : ContinuousAt (fun z : Params ρ n ↦ MvPolynomial.eval (dualHeadFrameParameters z) g) x :=
    hC.continuousAt.comp' (continuousAt_dualHeadFrameParameters x hX)
  have hQ : ∀ᶠ z in 𝓝 x, MvPolynomial.eval (dualHeadFrameParameters z) g ≠ 0 :=
    hGAt.eventually_ne (by rwa [hXY])
  obtain ⟨z, hz, hgZ⟩ := (dense_eval_ne_zero hf).inter_nhds_nonempty hQ
  obtain ⟨hzF, _, hCount⟩ := hF z hz
  have hCount' := (hG (dualHeadFrameParameters z) hgZ).2.2
  rw [← hCount, ← hCount']
  exact Nat.card_congr (headFlagIncidenceFiberEquivOrthogonal K hK hp z hzF)

end QtSelection.LR.Horn
