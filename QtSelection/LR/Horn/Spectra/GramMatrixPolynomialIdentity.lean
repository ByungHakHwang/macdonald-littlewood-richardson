import QtSelection.LR.Horn.Spectra.RightMatrixPolynomialAction

/-!
# Polynomial identities evaluated on Gram matrices

Real and imaginary matrix entries are independent complex variables
after complexification. A complex polynomial vanishing on all Gram
matrices therefore vanishes on every square matrix.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {m : Type*} [Fintype m] [DecidableEq m]

private abbrev Mat (m : Type*) := Matrix m m ℂ
private abbrev GramVariable (m : Type*) := Bool × m × m

private def matrixPlusImag (z : GramVariable m → ℂ) : Mat m := Matrix.of fun i j ↦
  z (false,i,j) + Complex.I * z (true,i,j)

private def matrixMinusImag (z : GramVariable m → ℂ) : Mat m := Matrix.of fun i j ↦
  z (false,i,j) - Complex.I * z (true,i,j)

private def gramEntryPolynomial (ij : m×m) : MvPolynomial (GramVariable m) ℂ :=
  ∑ k : m, (MvPolynomial.X (false,k,ij.1) - MvPolynomial.C Complex.I * MvPolynomial.X (true,k,ij.1)) *
    (MvPolynomial.X (false,k,ij.2) + MvPolynomial.C Complex.I * MvPolynomial.X (true,k,ij.2))

omit [DecidableEq m] in
private theorem eval_aeval_gramEntry (p : MvPolynomial (m×m) ℂ) (z : GramVariable m → ℂ) :
    MvPolynomial.eval z (MvPolynomial.aeval gramEntryPolynomial p) =
      matrixPolynomialEval ((matrixMinusImag z)ᵀ * matrixPlusImag z) p := by
  change MvPolynomial.aeval z (MvPolynomial.aeval gramEntryPolynomial p) = MvPolynomial.aeval _ p
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun y ↦ MvPolynomial.aeval y p)
  funext ij
  change MvPolynomial.eval z (gramEntryPolynomial ij) = ((matrixMinusImag z)ᵀ * matrixPlusImag z) ij.1 ij.2
  simp [gramEntryPolynomial, matrixMinusImag, matrixPlusImag, Matrix.mul_apply]

omit [DecidableEq m] [Fintype m] in
private theorem matrixMinusImag_transpose_eq_adjoint_of_reals (z : GramVariable m → ℂ)
    (hz : ∀ i, z i ∈ Set.range (Complex.ofReal : ℝ → ℂ)) : (matrixMinusImag z)ᵀ = (matrixPlusImag z)ᴴ := by
  ext i j
  obtain ⟨r,hr⟩ := hz (false,j,i)
  obtain ⟨s,hs⟩ := hz (true,j,i)
  rw [Matrix.transpose_apply, Matrix.conjTranspose_apply]
  change z (false,j,i) - Complex.I * z (true,j,i) = star (z (false,j,i) + Complex.I * z (true,j,i))
  rw [← hr, ← hs]
  simp [sub_eq_add_neg]

/-- A polynomial that vanishes at `Gᴴ * G` for every complex square
matrix `G` is the zero polynomial. -/
theorem matrixPolynomial_eq_zero_of_eval_gram_eq_zero {p : MvPolynomial (m×m) ℂ}
    (h : ∀ G : Mat m, matrixPolynomialEval (Gᴴ*G) p = 0) : p = 0 := by
  let q := MvPolynomial.aeval gramEntryPolynomial p
  have hq : q = 0 := by
    apply MvPolynomial.funext_set (fun _ : GramVariable m ↦ Set.range (Complex.ofReal : ℝ → ℂ))
      (fun _ ↦ Set.infinite_range_of_injective Complex.ofReal_injective)
    intro z hz
    rw [show q = MvPolynomial.aeval gramEntryPolynomial p from rfl, eval_aeval_gramEntry,
      matrixMinusImag_transpose_eq_adjoint_of_reals z (fun i ↦ hz i (Set.mem_univ _)), map_zero]
    exact h (matrixPlusImag z)
  apply matrixPolynomial_ext
  intro G
  let E : Mat m := 1
  let z : GramVariable m → ℂ := fun (s,i,j) ↦
    if s then -Complex.I * ((G i j - E i j)/2) else (G i j + E i j)/2
  have hPlus : matrixPlusImag z = G := by
    ext i j
    change (G i j + E i j)/2 + Complex.I * (-Complex.I * ((G i j - E i j)/2)) = G i j
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    ring
  have hMinus : matrixMinusImag z = E := by
    ext i j
    change (G i j + E i j)/2 - Complex.I * (-Complex.I * ((G i j - E i j)/2)) = E i j
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    ring
  have hEv := eval_aeval_gramEntry p z
  rw [hPlus,hMinus, show E = 1 from rfl, Matrix.transpose_one, Matrix.one_mul] at hEv
  change matrixPolynomialEval G p = 0
  rw [← hEv, show MvPolynomial.aeval gramEntryPolynomial p = 0 from hq, map_zero]

/-- It suffices to test Gram matrices of invertible matrices. -/
theorem matrixPolynomial_eq_zero_of_eval_gram_eq_zero_of_det_ne_zero {p : MvPolynomial (m×m) ℂ}
    (h : ∀ G : Mat m, G.det ≠ 0 → matrixPolynomialEval (Gᴴ*G) p = 0) : p = 0 := by
  let D := (Matrix.mvPolynomialX m m ℂ).det
  have hProd : D * p = 0 := by
    apply matrixPolynomial_eq_zero_of_eval_gram_eq_zero
    intro G
    let H := Gᴴ*G
    have hDet : matrixPolynomialEval H D = H.det :=
      Matrix.eval_det_mvPolynomialX m ℂ (fun ij ↦ H ij.1 ij.2)
    change MvPolynomial.eval (fun ij ↦ H ij.1 ij.2) (D*p) = 0
    rw [map_mul]
    change matrixPolynomialEval H D * matrixPolynomialEval H p = 0
    by_cases hG : G.det = 0
    · rw [hDet, show H.det = _ from Matrix.det_mul _ _,hG,mul_zero,zero_mul]
    · rw [h G hG,mul_zero]
  exact (mul_eq_zero.mp hProd).resolve_left (Matrix.det_mvPolynomialX_ne_zero m ℂ)

end QtSelection.LR.Horn
