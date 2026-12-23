import QtSelection.LR.Horn.Spectra.RotationTaylor
import QtSelection.LR.Horn.Spectra.SpectralContinuity

/-!
# Spectral realizations along compensated unitary rotations
-/

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator
open NormedSpace

namespace QtSelection.LR.Horn

private abbrev Square (ι : Type*) := Matrix ι ι ℂ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance compensatedRotationNormedAlgebraReal : NormedAlgebra ℝ (Square ι) :=
  NormedAlgebra.restrictScalars ℝ ℂ (Square ι)

local instance compensatedRotationNormedAlgebraRat : NormedAlgebra ℚ (Square ι) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Square ι)

/-- The rotated second summand together with the reverse change of frame. -/
def compensatedRotationCurve (A B X Y : Square ι) (t : ℝ) : Square ι :=
  exp ((-t) • Y) * (A + exp (t • X) * B * exp ((-t) • X)) * exp (t • Y)

theorem compensatedRotationCurve_isHermitian {A B X Y : Square ι}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hX : Xᴴ = -X) (hY : Yᴴ = -Y)
    (t : ℝ) : (compensatedRotationCurve A B X Y t).IsHermitian := by
  rw [compensatedRotationCurve, ← exp_smul_conjTranspose_of_skew X hX t,
    ← exp_smul_conjTranspose_of_skew Y hY t]
  exact Matrix.isHermitian_conjTranspose_mul_mul _ (hA.add
    (Matrix.isHermitian_mul_mul_conjTranspose _ hB))

@[simp]
theorem compensatedRotationCurve_zero (A B X Y : Square ι) :
    compensatedRotationCurve A B X Y 0 = A+B := by
  simp [compensatedRotationCurve]

theorem continuous_compensatedRotationCurve (A B X Y : Square ι) :
    Continuous (compensatedRotationCurve A B X Y) := by
  have hExp (K : Square ι) : Continuous (fun t : ℝ ↦ exp (t • K)) :=
    exp_continuous.comp (continuous_id.smul continuous_const)
  have hNeg (K : Square ι) : Continuous (fun t : ℝ ↦ exp ((-t) • K)) :=
    (hExp K).comp continuous_neg
  exact ((hNeg Y).mul (continuous_const.add (((hExp X).mul continuous_const).mul
    (hNeg X)))).mul (hExp Y)

private theorem charpoly_conjugate {A U : Square ι} (hU : Uᴴ*U = 1) :
    (U*A*Uᴴ).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- The actual compensated curve realizes the original two spectra at
every parameter. -/
theorem hermitianSpectra_compensatedRotationCurve {n : ℕ}
    (e : ι ≃ Fin n) {A B X Y : Square ι}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hX : Xᴴ = -X) (hY : Yᴴ = -Y)
    (t : ℝ) :
    HermitianSpectra (sortedSpectrum (hA.submatrix e.symm))
      (sortedSpectrum (hB.submatrix e.symm))
      (sortedSpectrum ((compensatedRotationCurve_isHermitian hA hB hX hY t).submatrix e.symm)) := by
  let U := exp (t • X)
  let V := exp (t • Y)
  have hU : Uᴴ*U = 1 := by
    change star U * U = 1
    exact Unitary.star_mul_self_of_mem (exp_smul_mem_unitary_of_skew X hX t)
  have hV : V*Vᴴ = 1 := by
    change V * star V = 1
    exact Unitary.mul_star_self_of_mem (exp_smul_mem_unitary_of_skew Y hY t)
  let G := U*B*Uᴴ
  let P := Vᴴ*A*V
  let Q := Vᴴ*G*V
  have hG : G.IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose U hB
  have hP : P.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul V hA
  have hQ : Q.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul V hG
  have hPPoly : P.charpoly = A.charpoly := by
    have h : (Vᴴ)ᴴ * Vᴴ = 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hV
    have he := charpoly_conjugate (A := A) h
    simpa only [Matrix.conjTranspose_conjTranspose] using he
  have hQPoly : Q.charpoly = B.charpoly := by
    have h : (Vᴴ)ᴴ * Vᴴ = 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hV
    have he := charpoly_conjugate (A := G) h
    rw [Matrix.conjTranspose_conjTranspose] at he
    exact he.trans (charpoly_conjugate hU)
  have hSum : P+Q = compensatedRotationCurve A B X Y t := by
    rw [compensatedRotationCurve, ← exp_smul_conjTranspose_of_skew X hX t,
      ← exp_smul_conjTranspose_of_skew Y hY t]
    change Vᴴ*A*V + Vᴴ*G*V = Vᴴ*(A+G)*V
    rw [Matrix.mul_add, Matrix.add_mul]
  refine ⟨Matrix.reindex e e P, Matrix.reindex e e Q, hP.submatrix _, hQ.submatrix _,
    ?_, ?_, ?_⟩
  · apply sortedSpectrum_eq_of_charpoly_eq
    change (Matrix.reindex e e P).charpoly = (Matrix.reindex e e A).charpoly
    simpa only [Matrix.charpoly_reindex] using hPPoly
  · apply sortedSpectrum_eq_of_charpoly_eq
    change (Matrix.reindex e e Q).charpoly = (Matrix.reindex e e B).charpoly
    simpa only [Matrix.charpoly_reindex] using hQPoly
  · exact sortedSpectrum_congr (congrArg (Matrix.reindex e e) hSum) _ _

/-- The actual ordered output curve is continuous. -/
theorem continuous_sortedSpectrum_compensatedRotationCurve {n : ℕ}
    (e : ι ≃ Fin n) {A B X Y : Square ι}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    Continuous (fun t ↦
      sortedSpectrum ((compensatedRotationCurve_isHermitian hA hB hX hY t).submatrix e.symm)) := by
  let f (t : ℝ) : selfAdjoint.submodule ℝ (Square (Fin n)) :=
    ⟨Matrix.reindex e e (compensatedRotationCurve A B X Y t),
      (compensatedRotationCurve_isHermitian hA hB hX hY t).submatrix e.symm⟩
  have hf : Continuous f := ((continuous_compensatedRotationCurve A B X Y).matrix_reindex e e).subtype_mk _
  let g (M : selfAdjoint.submodule ℝ (Square (Fin n))) :=
    sortedSpectrum (show M.val.IsHermitian from M.property)
  have hg : Continuous g := continuous_sortedSpectrum (n := n)
  change Continuous (g ∘ f)
  exact hg.comp hf

end QtSelection.LR.Horn
