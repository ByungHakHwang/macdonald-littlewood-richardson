import QtSelection.LR.Horn.Spectra.RotationTaylor
import QtSelection.LR.Horn.Spectra.SylvesterDifference

/-!
# Algebra of compensated rotations between two Hermitian blocks
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev BlockSquare (p q : ℕ) := Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ
variable {p q : ℕ}

/-- The skew-Hermitian generator with lower-left mixing block `X`. -/
def skewMix (X : Matrix (Fin q) (Fin p) ℂ) : BlockSquare p q :=
  Matrix.fromBlocks 0 (-Xᴴ) X 0

theorem skewMix_conjTranspose (X : Matrix (Fin q) (Fin p) ℂ) :
    (skewMix X)ᴴ = -skewMix X := by
  rw [skewMix, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]
  simp

/-- The Hermitian off-diagonal matrix with lower-left block `T`. -/
def hermitianMix (T : Matrix (Fin q) (Fin p) ℂ) : BlockSquare p q :=
  Matrix.fromBlocks 0 Tᴴ T 0

private theorem fromBlocks_sub {a b c d : Type*}
    (A A' : Matrix a b ℂ) (B B' : Matrix a d ℂ) (C C' : Matrix c b ℂ) (D D' : Matrix c d ℂ) :
    Matrix.fromBlocks A B C D - Matrix.fromBlocks A' B' C' D' =
      Matrix.fromBlocks (A-A') (B-B') (C-C') (D-D') := by
  rw [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  rfl

/-- The first-order off-diagonal block of conjugation is the Sylvester difference. -/
theorem matrixCommutator_skewMix_diagonal
    (X : Matrix (Fin q) (Fin p) ℂ) {A : Square p} {B : Square q}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    matrixCommutator (skewMix X) (Matrix.fromBlocks A 0 0 B) =
      hermitianMix (X*A-B*X) := by
  rw [matrixCommutator, skewMix, hermitianMix, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, fromBlocks_sub]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, sub_self,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hA.eq, hB.eq]
  congr 1
  rw [Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add]
  abel

/-- The commutator of a mixing generator with a Hermitian off-diagonal
matrix is block diagonal. -/
theorem matrixCommutator_skewMix_offDiagonal
    (X T : Matrix (Fin q) (Fin p) ℂ) :
    matrixCommutator (skewMix X) (hermitianMix T) =
      Matrix.fromBlocks (-Xᴴ*T-Tᴴ*X) 0 0 (X*Tᴴ+T*Xᴴ) := by
  rw [matrixCommutator, skewMix, hermitianMix, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, fromBlocks_sub]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, sub_self,
    Matrix.mul_neg, sub_neg_eq_add]

private theorem matrixCommutator_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K M : Matrix ι ι ℂ} (hK : Kᴴ = -K) (hM : M.IsHermitian) :
    (matrixCommutator K M).IsHermitian := by
  change (K*M-M*K)ᴴ = K*M-M*K
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hM.eq, hK,
    Matrix.mul_neg, Matrix.neg_mul, neg_sub_neg]

private theorem left_mixing_trace (X T : Matrix (Fin q) (Fin p) ℂ) :
    ((-Xᴴ*T-Tᴴ*X).trace).re = -2*((Xᴴ*T).trace).re := by
  rw [Matrix.neg_mul, Matrix.trace_sub, Matrix.trace_neg, Complex.sub_re, Complex.neg_re]
  have h : Tᴴ*X = (Xᴴ*T)ᴴ := by simp [Matrix.conjTranspose_mul]
  rw [h, Matrix.trace_conjTranspose]
  change -((Xᴴ*T).trace).re - ((Xᴴ*T).trace).re = _
  ring

private theorem trace_smul_re (a : ℝ) (A : Square p) :
    (Matrix.trace (a • A)).re = a * A.trace.re := by
  rw [Matrix.trace_smul]
  exact Complex.smul_re a _

/-- Taking the compensating generator obtained from the Sylvester inverse
cancels the linear term. The quadratic term is block diagonal and its
left trace is minus the signed Schur form. -/
theorem compensated_mixed_coefficients
    {A C : Square p} {B D : Square q}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) (hD : D.IsHermitian)
    (hN : IsUnit (sylvesterDifference (A+C) (B+D)).det)
    (u : Matrix (Fin (p*q)) (Fin 1) ℂ) :
    let M := sylvesterDifference C D
    let N := sylvesterDifference (A+C) (B+D)
    let X := sylvesterRect u
    let Y := sylvesterRect (N⁻¹*(M*u))
    let G := Matrix.fromBlocks C 0 0 D
    let H := Matrix.fromBlocks (A+C) 0 0 (B+D)
    let K := skewMix X
    let L := skewMix Y
    let P := (1/2 : ℝ) • matrixCommutator K (matrixCommutator K G) -
      matrixCommutator L (matrixCommutator K G) +
      (1/2 : ℝ) • matrixCommutator L (matrixCommutator L H)
    (matrixCommutator K G - matrixCommutator L H = 0) ∧
    ∃ (P₁ : Square p) (P₂ : Square q), P₁.IsHermitian ∧ P₂.IsHermitian ∧
      P = Matrix.fromBlocks P₁ 0 0 P₂ ∧
      P₁.trace.re = -((uᴴ*(M-M*N⁻¹*M)*u) 0 0).re := by
  let M := sylvesterDifference C D
  let N := sylvesterDifference (A+C) (B+D)
  let X := sylvesterRect u
  let Y := sylvesterRect (N⁻¹*(M*u))
  let G := Matrix.fromBlocks C (0 : Matrix (Fin p) (Fin q) ℂ) 0 D
  let H := Matrix.fromBlocks (A+C) (0 : Matrix (Fin p) (Fin q) ℂ) 0 (B+D)
  let K := skewMix X
  let L := skewMix Y
  let T := X*C-D*X
  have hG : G.IsHermitian := hC.fromBlocks (by simp) hD
  have hH : H.IsHermitian := (hA.add hC).fromBlocks (by simp) (hB.add hD)
  have hM := sylvesterDifference_isHermitian hC hD
  have hX : sylvesterColumn X = u := sylvesterColumn_rect u
  have hY : sylvesterColumn Y = N⁻¹*(M*u) := sylvesterColumn_rect _
  have hT : sylvesterColumn T = M*u := by
    rw [← sylvesterDifference_mul_column, hX]
  have hMove : Y*(A+C)-(B+D)*Y = T := by
    apply sylvesterColumn_injective
    rw [← sylvesterDifference_mul_column, hY, hT, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hN,
      Matrix.one_mul]
  have hKG : matrixCommutator K G = hermitianMix T :=
    matrixCommutator_skewMix_diagonal X hC hD
  have hLH : matrixCommutator L H = hermitianMix T := by
    rw [show L = skewMix Y from rfl, show H = _ from rfl,
      matrixCommutator_skewMix_diagonal Y (hA.add hC) (hB.add hD), hMove]
  refine ⟨by rw [hKG, hLH, sub_self], ?_⟩
  let P₁ := (1/2 : ℝ) • (-Xᴴ*T-Tᴴ*X) - (-Yᴴ*T-Tᴴ*Y) + (1/2 : ℝ) • (-Yᴴ*T-Tᴴ*Y)
  let P₂ := (1/2 : ℝ) • (X*Tᴴ+T*Xᴴ) - (Y*Tᴴ+T*Yᴴ) + (1/2 : ℝ) • (Y*Tᴴ+T*Yᴴ)
  let P := (1/2 : ℝ) • matrixCommutator K (matrixCommutator K G) -
    matrixCommutator L (matrixCommutator K G) +
    (1/2 : ℝ) • matrixCommutator L (matrixCommutator L H)
  have hP : P = Matrix.fromBlocks P₁ 0 0 P₂ := by
    change (1/2 : ℝ) • matrixCommutator (skewMix X) (matrixCommutator K G) -
      matrixCommutator (skewMix Y) (matrixCommutator K G) +
      (1/2 : ℝ) • matrixCommutator (skewMix Y) (matrixCommutator L H) = _
    rw [hKG, hLH, matrixCommutator_skewMix_offDiagonal, matrixCommutator_skewMix_offDiagonal,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_smul, fromBlocks_sub, Matrix.fromBlocks_add]
    simp only [smul_zero, sub_zero, add_zero, P₁, P₂]
  have hKh := skewMix_conjTranspose X
  have hLh := skewMix_conjTranspose Y
  have hPh : P.IsHermitian :=
    (((matrixCommutator_isHermitian hKh (matrixCommutator_isHermitian hKh hG)).smul
      (IsSelfAdjoint.all (1/2 : ℝ))).sub
      (matrixCommutator_isHermitian hLh (matrixCommutator_isHermitian hKh hG))).add
      ((matrixCommutator_isHermitian hLh (matrixCommutator_isHermitian hLh hH)).smul
        (IsSelfAdjoint.all (1/2 : ℝ)))
  rw [hP] at hPh
  obtain ⟨hP₁, _, _, hP₂⟩ := Matrix.isHermitian_fromBlocks_iff.mp hPh
  refine ⟨P₁, P₂, hP₁, hP₂, hP, ?_⟩
  have hTr : P₁.trace.re = - (Xᴴ*T).trace.re + (Yᴴ*T).trace.re := by
    change (Matrix.trace ((1/2 : ℝ) • (-Xᴴ*T-Tᴴ*X) - (-Yᴴ*T-Tᴴ*Y) +
      (1/2 : ℝ) • (-Yᴴ*T-Tᴴ*Y))).re = _
    rw [Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re, trace_smul_re,
      trace_smul_re, left_mixing_trace, left_mixing_trace]
    ring
  have hQ : uᴴ*(M-M*N⁻¹*M)*u = uᴴ*(M*u)-(M*u)ᴴ*(N⁻¹*(M*u)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.conjTranspose_mul, hM.eq]
    simp only [Matrix.mul_assoc]
    rfl
  have hConjTr : (Tᴴ*Y).trace.re = (Yᴴ*T).trace.re := by
    rw [show Tᴴ*Y = (Yᴴ*T)ᴴ from by simp [Matrix.conjTranspose_mul],
      Matrix.trace_conjTranspose]
    rfl
  rw [hTr, hQ, Matrix.sub_apply, Complex.sub_re, ← hY, ← hT, ← hX,
    sylvesterColumn_conjTranspose_mul, sylvesterColumn_conjTranspose_mul, hConjTr]
  ring

end QtSelection.LR.Horn
