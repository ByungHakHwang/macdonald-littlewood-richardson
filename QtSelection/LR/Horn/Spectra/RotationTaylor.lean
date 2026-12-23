import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# The quadratic Taylor expansion of a matrix rotation

The remainder of the exponential has cubic order in the Euclidean
operator norm. For a skew-Hermitian generator the rotations are unitary,
with adjoint given by the opposite parameter.
-/

noncomputable section

open Filter NormedSpace Asymptotics
open scoped Matrix Matrix.Norms.L2Operator Topology Asymptotics

namespace QtSelection.LR.Horn

private abbrev Square (ι : Type*) := Matrix ι ι ℂ

local instance rotationTaylorNormedAlgebraReal (ι : Type*) [Fintype ι] [DecidableEq ι] :
    NormedAlgebra ℝ (Square ι) :=
  NormedAlgebra.restrictScalars ℝ ℂ (Square ι)

local instance rotationTaylorNormedAlgebraRat (ι : Type*) [Fintype ι] [DecidableEq ι] :
    NormedAlgebra ℚ (Square ι) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Square ι)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem rotation_expSeries_partialSum (K : Square ι) (t : ℝ) :
    (expSeries ℝ (Square ι)).partialSum 3 (t • K) =
      1 + t • K + (t ^ 2 / 2) • K ^ 2 := by
  unfold FormalMultilinearSeries.partialSum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, expSeries_apply_eq]
  norm_num [Nat.factorial, smul_pow, smul_smul, div_eq_mul_inv, mul_comm]

/-- The quadratic Taylor remainder of the exponential is bounded by a
constant times the cube of the real parameter near zero. -/
theorem exp_smul_sub_quadratic_isBigO (K : Square ι) :
    (fun t : ℝ ↦ exp (t • K) - (1 + t • K + (t ^ 2 / 2) • K ^ 2))
      =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
  have hc : Continuous (fun t : ℝ ↦ t • K) := continuous_id.smul continuous_const
  have ht : Tendsto (fun t : ℝ ↦ t • K) (𝓝 0) (𝓝 (0 : Square ι)) := by
    simpa only [zero_smul] using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hSeries : HasFPowerSeriesAt (exp : Square ι → Square ι) (expSeries ℝ (Square ι)) 0 :=
    exp_hasFPowerSeriesAt_zero
  have hExp := hSeries.isBigO_sub_partialSum_pow 3
  have hRemainder := hExp.comp_tendsto ht
  have hNorm : (fun t : ℝ ↦ ‖t • K‖ ^ 3) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
    rw [← isBigO_norm_right]
    simp_rw [norm_pow]
    refine (isBigO_const_mul_self (‖K‖ ^ 3) (fun t : ℝ ↦ ‖t‖ ^ 3) (𝓝 0)).congr_left
      (fun t ↦ ?_)
    rw [norm_smul, mul_pow, mul_comm]
  refine (hRemainder.trans hNorm).congr_left (fun t ↦ ?_)
  simp only [Function.comp_apply, zero_add, rotation_expSeries_partialSum]

omit [Fintype ι] [DecidableEq ι] in
private theorem rotation_generator_conjTranspose (K : Square ι) (hK : Kᴴ = -K) (t : ℝ) :
    (t • K)ᴴ = (-t) • K := by
  rw [Matrix.conjTranspose_smul, star_trivial, hK, smul_neg, neg_smul]

/-- The adjoint of the rotation has parameter `-t`. -/
theorem exp_smul_conjTranspose_of_skew (K : Square ι) (hK : Kᴴ = -K) (t : ℝ) :
    (exp (t • K))ᴴ = exp ((-t) • K) := by
  rw [← Matrix.exp_conjTranspose, rotation_generator_conjTranspose K hK t]

/-- Every real exponential of a skew-Hermitian matrix is unitary. -/
theorem exp_smul_mem_unitary_of_skew (K : Square ι) (hK : Kᴴ = -K) (t : ℝ) :
    exp (t • K) ∈ unitary (Square ι) := by
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff]
  change (t • K)ᴴ = -(t • K)
  rw [rotation_generator_conjTranspose K hK t, neg_smul]


/-- The commutator appearing in the derivatives of matrix conjugation. -/
def matrixCommutator (K B : Square ι) : Square ι := K * B - B * K

private def quadraticPath (a b c : Square ι) (t : ℝ) : Square ι :=
  a + t • b + t ^ 2 • c

omit [Fintype ι] [DecidableEq ι] in
private theorem continuous_quadraticPath (a b c : Square ι) : Continuous (quadraticPath a b c) := by
  unfold quadraticPath
  exact (continuous_const.add (continuous_id.smul continuous_const)).add
    ((continuous_id.pow 2).smul continuous_const)

private theorem isBigO_monomial (a : Square ι) (k : ℕ) :
    (fun t : ℝ ↦ t ^ k • a) =O[𝓝 0] (fun t : ℝ ↦ t ^ k) := by
  refine isBigO_iff.mpr ⟨‖a‖, Eventually.of_forall (fun t ↦ ?_)⟩
  rw [norm_smul, mul_comm]

omit [DecidableEq ι] in
private theorem quadraticPath_mul_remainder (a b c d e f : Square ι) (t : ℝ) :
    quadraticPath a b c t * quadraticPath d e f t -
      quadraticPath (a * d) (b * d + a * e) (c * d + b * e + a * f) t =
      t ^ 3 • (b * f + c * e) + t ^ 4 • (c * f) := by
  simp only [quadraticPath, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_add]
  module

private theorem quadratic_expansion_mul (u v : ℝ → Square ι)
    (a b c d e f : Square ι)
    (hu : (fun t ↦ u t - quadraticPath a b c t) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3))
    (hv : (fun t ↦ v t - quadraticPath d e f t) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3)) :
    (fun t ↦ u t * v t -
      quadraticPath (a * d) (b * d + a * e) (c * d + b * e + a * f) t)
      =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
  have hSmall : (fun t : ℝ ↦ t ^ 3) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa only [pow_zero] using (isLittleO_pow_pow (𝕜 := ℝ) (by decide : 0 < 3)).isBigO
  have hBound (x y z : Square ι) :
      quadraticPath x y z =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (continuous_quadraticPath x y z).continuousAt.tendsto.isBigO_one ℝ
  have hV : v =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (IsBigO.congr_of_sub (hv.trans hSmall)).mpr (hBound d e f)
  have hLeft : (fun t ↦ (u t - quadraticPath a b c t) * v t) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
    simpa only [mul_one] using hu.mul hV
  have hRight : (fun t ↦ quadraticPath a b c t * (v t - quadraticPath d e f t))
      =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
    simpa only [one_mul] using (hBound a b c).mul hv
  have hPoly : (fun t ↦ quadraticPath a b c t * quadraticPath d e f t -
      quadraticPath (a * d) (b * d + a * e) (c * d + b * e + a * f) t)
      =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
    have hTail := (isBigO_monomial (c * f) 4).trans
      (isLittleO_pow_pow (𝕜 := ℝ) (by decide : 3 < 4)).isBigO
    exact ((isBigO_monomial (b * f + c * e) 3).add hTail).congr_left
      (fun t ↦ (quadraticPath_mul_remainder a b c d e f t).symm)
  refine ((hLeft.add hRight).add hPoly).congr_left (fun t ↦ ?_)
  noncomm_ring

private theorem quadratic_expansion_exp (K : Square ι) :
    (fun t ↦ exp (t • K) - quadraticPath 1 K ((1 / 2 : ℝ) • K ^ 2) t)
      =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
  refine (exp_smul_sub_quadratic_isBigO K).congr_left (fun t ↦ ?_)
  unfold quadraticPath
  rw [smul_smul]
  congr 3
  ring

private theorem quadratic_expansion_conjugation (K : Square ι) (u : ℝ → Square ι)
    (a b c : Square ι)
    (hu : (fun t ↦ u t - quadraticPath a b c t) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3)) :
    (fun t ↦ exp (t • K) * u t * exp ((-t) • K) -
      quadraticPath a (b + matrixCommutator K a)
        (c + matrixCommutator K b + (1 / 2 : ℝ) • matrixCommutator K (matrixCommutator K a)) t)
      =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
  let q := (1 / 2 : ℝ) • K ^ 2
  have hLeft := quadratic_expansion_mul (fun t ↦ exp (t • K)) u 1 K q a b c
    (quadratic_expansion_exp K) hu
  have hRight := quadratic_expansion_mul (fun t ↦ exp (t • K) * u t)
    (fun t ↦ exp (t • (-K))) (1 * a) (K * a + 1 * b) (q * a + K * b + 1 * c)
    1 (-K) ((1 / 2 : ℝ) • (-K) ^ 2) hLeft (quadratic_expansion_exp (-K))
  have hFirst : (K * a + 1 * b) * 1 + 1 * a * (-K) =
      b + matrixCommutator K a := by
    simp only [mul_one, one_mul, Matrix.mul_neg, matrixCommutator]
    abel
  have hSecond : (q * a + K * b + 1 * c) * 1 + (K * a + 1 * b) * (-K) +
        1 * a * ((1 / 2 : ℝ) • (-K) ^ 2) =
      c + matrixCommutator K b + (1 / 2 : ℝ) • matrixCommutator K (matrixCommutator K a) := by
    simp only [q, mul_one, one_mul, Matrix.mul_neg, even_two.neg_pow, pow_two,
      matrixCommutator, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, smul_sub]
    module
  refine hRight.congr_left (fun t ↦ ?_)
  rw [hFirst, hSecond]
  simp only [one_mul, mul_one, smul_neg, neg_smul]

private theorem quadratic_expansion_constant_conjugation (K B : Square ι) :
    (fun t ↦ exp (t • K) * B * exp ((-t) • K) -
      quadraticPath B (matrixCommutator K B)
        ((1 / 2 : ℝ) • matrixCommutator K (matrixCommutator K B)) t)
      =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
  have h : (fun t ↦ B - quadraticPath B 0 0 t) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
    simp only [quadraticPath, smul_zero, add_zero, sub_self]
    exact isBigO_zero _ _
  simpa [matrixCommutator] using quadratic_expansion_conjugation K (fun _ ↦ B) B 0 0 h

omit [DecidableEq ι] in
private theorem matrixCommutator_neg_left (K B : Square ι) :
    matrixCommutator (-K) B = -matrixCommutator K B := by
  simp only [matrixCommutator, Matrix.neg_mul, Matrix.mul_neg]
  abel

omit [DecidableEq ι] in
private theorem matrixCommutator_neg_right (K B : Square ι) :
    matrixCommutator K (-B) = -matrixCommutator K B := by
  simp only [matrixCommutator, Matrix.neg_mul, Matrix.mul_neg]
  abel

/-- The second order expansion after rotating one summand and conjugating
the full sum by a second rotation with opposite parameter. -/
theorem compensated_exp_conjugation_sub_quadratic_isLittleO (A B X Y : Square ι) :
    (fun t : ℝ ↦ exp ((-t) • Y) * (A + exp (t • X) * B * exp ((-t) • X)) * exp (t • Y) -
      (A + B + t • (matrixCommutator X B - matrixCommutator Y (A + B)) +
        t ^ 2 • ((1 / 2 : ℝ) • matrixCommutator X (matrixCommutator X B) -
          matrixCommutator Y (matrixCommutator X B) +
          (1 / 2 : ℝ) • matrixCommutator Y (matrixCommutator Y (A + B)))))
      =o[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
  let f (t : ℝ) := A + exp (t • X) * B * exp ((-t) • X)
  let c := (1 / 2 : ℝ) • matrixCommutator X (matrixCommutator X B)
  have hf : (fun t ↦ f t - quadraticPath (A + B) (matrixCommutator X B) c t)
      =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
    refine (quadratic_expansion_constant_conjugation X B).congr_left (fun t ↦ ?_)
    unfold quadraticPath f c
    abel
  have h := quadratic_expansion_conjugation (-Y) f (A + B) (matrixCommutator X B) c hf
  have hO := h.trans_isLittleO (isLittleO_pow_pow (𝕜 := ℝ) (by decide : 2 < 3))
  simpa only [quadraticPath, f, c, matrixCommutator_neg_left, matrixCommutator_neg_right,
    neg_neg, smul_neg, neg_smul, sub_eq_add_neg] using hO

end QtSelection.LR.Horn
