import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import QtSelection.LR.Horn.Spectra.OrbitTangent

/-!
# Local realization of trace-preserving changes of a Hermitian sum

Varying the summands by unitary conjugation realizes a neighborhood in the
trace hyperplane whenever the infinitesimal conjugation map is surjective.
-/

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator RightActions Topology
open Filter NormedSpace

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

local instance (n : ℕ) : NormedAlgebra ℝ (Square n) :=
  NormedAlgebra.restrictScalars ℝ ℂ (Square n)

local instance (n : ℕ) : NormedAlgebra ℚ (Square n) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Square n)

private abbrev Skew (n : ℕ) := skewAdjoint.submodule ℝ (Square n)

private def expConjugate (A X : Square n) : Square n :=
  exp X * A * exp (-X)

private def expUnitary (X : Skew n) : unitary (Square n) :=
  ⟨exp X.val, exp_mem_unitary_of_mem_skewAdjoint X.property⟩

private theorem expConjugate_eq_unitary (A : Square n) (X : Skew n) :
    expConjugate A X.val = Unitary.conjStarAlgAut ℂ _ (expUnitary X) A := by
  change exp X.val * A * exp (-X.val) = exp X.val * A * (exp X.val)ᴴ
  rw [← Matrix.exp_conjTranspose, show X.valᴴ = -X.val from X.property]

/-- Unitary conjugation preserves Hermitian matrices. -/
theorem isHermitian_unitary_conjugate {A : Square n} (hA : A.IsHermitian)
    (U : unitary (Square n)) : (Unitary.conjStarAlgAut ℂ _ U A).IsHermitian := by
  change star (Unitary.conjStarAlgAut ℂ _ U A) = _
  rw [← map_star, show star A = A from hA]

/-- Unitary conjugation preserves the decreasing eigenvalue list. -/
theorem sortedSpectrum_unitary_conjugate {A : Square n} (hA : A.IsHermitian)
    (U : unitary (Square n)) : sortedSpectrum (isHermitian_unitary_conjugate hA U) =
      sortedSpectrum hA := by
  apply sortedSpectrum_eq_of_charpoly_eq
  rw [Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc,
    Unitary.coe_star_mul_self, one_mul]

private theorem trace_unitary_conjugate (A : Square n) (U : unitary (Square n)) :
    (Unitary.conjStarAlgAut ℂ _ U A).trace = A.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc,
    Unitary.coe_star_mul_self, one_mul]

private def ambientTangent (A : Square n) : Square n →L[ℝ] Square n :=
  (LinearMap.mulRight ℝ A - LinearMap.mulLeft ℝ A).toContinuousLinearMap

private theorem hasStrictFDerivAt_expConjugate (A : Square n) :
    HasStrictFDerivAt (expConjugate A) (ambientTangent A) 0 := by
  have hExp : HasStrictFDerivAt (exp : Square n → Square n) (1 : Square n →L[ℝ] Square n) 0 :=
    hasStrictFDerivAt_exp_zero
  have hExpNeg : HasStrictFDerivAt (fun X : Square n ↦ exp (-X))
      (-(1 : Square n →L[ℝ] Square n)) 0 := by
    have hExp' : HasStrictFDerivAt (exp : Square n → Square n)
        (1 : Square n →L[ℝ] Square n) (-(0 : Square n)) := by simpa only [neg_zero] using hExp
    have h := hExp'.comp 0 (hasStrictFDerivAt_id (0 : Square n)).neg
    have hEq : (1 : Square n →L[ℝ] Square n).comp
        (-(ContinuousLinearMap.id ℝ (Square n))) = -1 := by
      apply ContinuousLinearMap.ext
      intro X
      rfl
    rw [hEq] at h
    exact h
  have h := (hExp.mul_const' A).mul' hExpNeg
  have hEq : (exp 0 * A) • (-(1 : Square n →L[ℝ] Square n)) +
      ((1 : Square n →L[ℝ] Square n) <• A) <• exp (-(0 : Square n)) =
      ambientTangent A := by
    apply ContinuousLinearMap.ext
    intro X
    change exp 0 * A * (-X) + X * A * exp (-(0 : Square n)) = X * A - A * X
    simp [NormedSpace.exp_zero, sub_eq_add_neg, add_comm]
  rw [hEq] at h
  exact h

private def expSumDifference (A B : Square n) (X : Skew n × Skew n) : Square n :=
  expConjugate A X.1.val + expConjugate B X.2.val - (A + B)

private theorem expSumDifference_mem {A B : Square n} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (X : Skew n × Skew n) :
    expSumDifference A B X ∈ tracelessHermitian n := by
  rw [expSumDifference, expConjugate_eq_unitary, expConjugate_eq_unitary]
  apply mem_tracelessHermitian.mpr
  refine ⟨((isHermitian_unitary_conjugate hA _).add
    (isHermitian_unitary_conjugate hB _)).sub (hA.add hB), ?_⟩
  simp only [Matrix.trace_sub, Matrix.trace_add, trace_unitary_conjugate, sub_self, Complex.zero_re]

private theorem hasStrictFDerivAt_expSumDifference {A B : Square n} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    HasStrictFDerivAt (expSumDifference A B)
      ((tracelessHermitian n).subtypeL.comp (sumOrbitTangent hA hB).toContinuousLinearMap) 0 := by
  let P₁ : Skew n × Skew n →L[ℝ] Square n :=
    (Skew n).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)
  let P₂ : Skew n × Skew n →L[ℝ] Square n :=
    (Skew n).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)
  have hA' : HasStrictFDerivAt (expConjugate A) (ambientTangent A) (P₁ 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_expConjugate A
  have hB' : HasStrictFDerivAt (expConjugate B) (ambientTangent B) (P₂ 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_expConjugate B
  have h := ((hA'.comp 0 P₁.hasStrictFDerivAt).add
    (hB'.comp 0 P₂.hasStrictFDerivAt)).sub_const (A + B)
  have hEq : (ambientTangent A).comp P₁ + (ambientTangent B).comp P₂ =
      (tracelessHermitian n).subtypeL.comp (sumOrbitTangent hA hB).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro X
    rfl
  rw [hEq] at h
  exact h

/-- If the common traceless Hermitian commutant vanishes, every sufficiently small
trace-preserving Hermitian perturbation of the sum is a sum of unitary conjugates
of the original summands. -/
theorem eventually_add_eq_unitary_conjugates_of_traceless_commutant {A B : Square n}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hComm : ∀ T : tracelessHermitian n, Commute T.val A → Commute T.val B → T = 0) :
    ∀ᶠ H : tracelessHermitian n in 𝓝 0,
      ∃ U V : unitary (Square n),
        Unitary.conjStarAlgAut ℂ _ U A + Unitary.conjStarAlgAut ℂ _ V B =
          A + B + H.val := by
  let T := tracelessHermitian n
  let D := (sumOrbitTangent hA hB).toContinuousLinearMap
  obtain ⟨S, hS⟩ := D.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ((sumOrbitTangent_surjective_iff hA hB).mpr hComm))
  obtain ⟨p, hp⟩ := T.subtype.exists_leftInverse_of_injective T.ker_subtype
  let P := p.toContinuousLinearMap
  have hP (H : T) : P H.val = H := LinearMap.congr_fun hp H
  let F : T → T := fun H ↦ P (expSumDifference A B (S H))
  have hExp : HasStrictFDerivAt (expSumDifference A B) (T.subtypeL.comp D) (S 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_expSumDifference hA hB
  let E := ContinuousLinearEquiv.refl ℝ T
  have hF : HasStrictFDerivAt F (E : T →L[ℝ] T) 0 := by
    have h := P.hasStrictFDerivAt.comp 0 (hExp.comp 0 S.hasStrictFDerivAt)
    have hEq : P.comp ((T.subtypeL.comp D).comp S) = (E : T →L[ℝ] T) := by
      apply ContinuousLinearMap.ext
      intro H
      change P (D (S H)).val = H
      rw [hP]
      exact DFunLike.congr_fun hS H
    rw [hEq] at h
    exact h
  have hF0 : F 0 = 0 := by
    simp [F, expSumDifference, expConjugate, NormedSpace.exp_zero]
  have hLocal := hF.eventually_right_inverse
  rw [hF0] at hLocal
  filter_upwards [hLocal] with H hH
  let X := S (hF.localInverse F E 0 H)
  let G : T := ⟨expSumDifference A B X, expSumDifference_mem hA hB X⟩
  change P G.val = H at hH
  rw [hP] at hH
  refine ⟨expUnitary X.1, expUnitary X.2, ?_⟩
  have hEq : expSumDifference A B X = H.val := congrArg Subtype.val hH
  unfold expSumDifference at hEq
  rw [expConjugate_eq_unitary, expConjugate_eq_unitary] at hEq
  exact (sub_eq_iff_eq_add.mp hEq).trans (add_comm _ _)

end QtSelection.LR.Horn
