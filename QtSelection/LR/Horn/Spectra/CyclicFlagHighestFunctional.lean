import QtSelection.LR.Horn.Spectra.GramMatrixPolynomialIdentity
import QtSelection.LR.Horn.Spectra.CyclicFlagPolynomialAction
import QtSelection.LR.Horn.Spectra.CyclicFlagSimpleRepresentation
import QtSelection.LR.Horn.Spectra.SquarePrefixQR

/-!
# Recognizing the head character of a cyclic flag module

A nonzero lower-unitriangular invariant functional with a diagonal
character pairs nontrivially with the cyclic head. QR factorization
and polynomial identity on Gram matrices prove that pairing property.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private theorem exists_diagonal_mul_lowerUnitriangular (A : Mat n) (hA : A.IsLowerTriangular)
    (hDiag : ∀ i, A i i ≠ 0) :
    ∃ L : Mat n, L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ A = Matrix.diagonal (fun i ↦ A i i) * L := by
  let L := Matrix.diagonal (fun i ↦ (A i i)⁻¹) * A
  refine ⟨L,?_,?_,?_⟩
  · intro i j hij
    have hAij : A i j = 0 := hA hij
    change (Matrix.diagonal (fun k ↦ (A k k)⁻¹) * A : Mat n) i j = 0
    rw [Matrix.diagonal_mul, hAij, mul_zero]
  · intro i
    change (Matrix.diagonal (fun k ↦ (A k k)⁻¹) * A : Mat n) i i = 1
    rw [Matrix.diagonal_mul, inv_mul_cancel₀ (hDiag i)]
  · ext i j
    change A i j = (Matrix.diagonal (fun k ↦ A k k) * (Matrix.diagonal (fun k ↦ (A k k)⁻¹) * A) : Mat n) i j
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc, mul_inv_cancel₀ (hDiag i), one_mul]

/-- A lower-unitriangular invariant functional, scalar on diagonal
actions, cannot vanish on a cyclic vector acted on by scalars under
upper triangular matrices. -/
theorem dualFunctional_apply_ne_zero_of_cyclic_triangular {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Mat n) V) {d : ℕ} (hPoly : HasHomogeneousMatrixCoefficients ρ d)
    (w : V) (hW : Submodule.span ℂ (Set.range fun G ↦ ρ G w) = ⊤)
    (hUpper : ∀ R : Mat n, R.IsUpperTriangular → ∃ c : ℂ, ρ R w = c • w)
    (f : Module.Dual ℂ V) (hF : f ≠ 0)
    (hLower : ∀ L : Mat n, L.IsLowerTriangular → (∀ i, L i i = 1) → ∀ v, f (ρ L v) = f v)
    (hDiagonal : ∀ u : Fin n → ℂ, (∀ i, u i ≠ 0) → ∃ c : ℂ, ∀ v, f (ρ (Matrix.diagonal u) v) = c * f v) :
    f w ≠ 0 := by
  intro hZero
  have hGram (A : Mat n) (hA : A.det ≠ 0) : f (ρ (Aᴴ*A) w) = 0 := by
    obtain ⟨Q,R,hR,hQR⟩ := exists_unitary_mul_upperTriangular A
    have hD : R.det ≠ 0 := by
      rw [hQR, Matrix.det_mul] at hA
      exact right_ne_zero_of_mul hA
    have hRdiag (i : Fin n) : R i i ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular hR] at hD
      exact Finset.prod_ne_zero_iff.mp hD i (Finset.mem_univ _)
    have hL : Rᴴ.IsLowerTriangular := by
      intro i j hij
      have hRji : R j i = 0 := hR (show i < j from hij)
      exact (Matrix.conjTranspose_apply _ _ _).trans (by rw [hRji,star_zero])
    have hLdiag (i : Fin n) : Rᴴ i i ≠ 0 := by
      rw [Matrix.conjTranspose_apply]
      exact star_ne_zero.mpr (hRdiag i)
    obtain ⟨L,hLo,hLd,hDL⟩ := exists_diagonal_mul_lowerUnitriangular Rᴴ hL hLdiag
    obtain ⟨c,hAct⟩ := hUpper R hR
    obtain ⟨e,hFun⟩ := hDiagonal (fun i ↦ Rᴴ i i) hLdiag
    have hGramEq : Aᴴ*A = Rᴴ*R := by
      rw [hQR, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Q : Mat n) R,
        show (Q : Mat n)ᴴ * (Q : Mat n) = 1 from Unitary.coe_star_mul_self Q, Matrix.one_mul]
    rw [hGramEq, map_mul, Module.End.mul_apply, hAct, map_smul, map_smul, hDL, map_mul,
      Module.End.mul_apply, hFun, hLower L hLo hLd, hZero, mul_zero, smul_zero]
  let p := representationCoefficientPolynomial hPoly f w
  have hP : p = 0 := matrixPolynomial_eq_zero_of_eval_gram_eq_zero_of_det_ne_zero (fun G hG ↦
    (matrixPolynomialEval_representationCoefficientPolynomial hPoly f w (Gᴴ*G)).trans (hGram G hG))
  have hKer : Submodule.span ℂ (Set.range fun G ↦ ρ G w) ≤ f.ker := Submodule.span_le.mpr (by
    rintro _ ⟨G,rfl⟩
    have hEv := matrixPolynomialEval_representationCoefficientPolynomial hPoly f w G
    change MvPolynomial.eval _ p = _ at hEv
    rw [hP,map_zero] at hEv
    exact hEv.symm)
  rw [hW] at hKer
  exact hF (LinearMap.ker_eq_top.mp (top_unique hKer))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℕ}

/-- The standard vector of a flag module is scalar under every upper
triangular matrix, including singular matrices. -/
theorem standardCyclicFlagVector_upperTriangular (h : ∀ s, r s ≤ n) (N : ι → ℕ) (R : Mat n)
    (hR : R.IsUpperTriangular) : ∃ c : ℂ,
    (cyclicPluckerFlagSpan h N).toRepresentation R (standardCyclicFlagVector h N) =
      c • standardCyclicFlagVector h N := by
  refine ⟨flagPrefixCharacter h N (fun _ ↦ R), Subtype.ext ?_⟩
  change pluckerTensorRepresentation r N R (cyclicPluckerFlagVector h N 1) =
    flagPrefixCharacter h N (fun _ ↦ R) • cyclicPluckerFlagVector h N 1
  rw [pluckerTensorRepresentation_cyclicPluckerFlagVector, Matrix.mul_one]
  have hEq := flagPrefixTensor_mul_right h N (fun _ ↦ (1 : Mat n)) (fun _ ↦ R) (fun _ ↦ hR)
  simp only [Matrix.one_mul] at hEq
  exact congrArg (WithLp.toLp 2) hEq

end QtSelection.LR.Horn
