import QtSelection.Geometry.Character.PolynomialEvaluationKoszul

/-!
# Semilinear coefficient maps on the shifted polynomial equations
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

open Column MvPolynomial

universe u


variable (K B : Type u) [CommRing K] [CommRing B] [Algebra K B] {n : ℕ}

local notation "P" => MvPolynomial (Fin n) K
local notation "D" => P ⊗[K] B

/-- The polynomial action on the extended coefficients is semilinear
for the automorphism of the polynomial ring. -/
theorem polynomialShiftCongr_comp_algebraMap (σ : P ≃ₐ[K] P) (ψ : B ≃ₐ[K] B) :
    (Algebra.TensorProduct.congr σ ψ).toRingHom.comp (algebraMap P D) =
      (algebraMap P D).comp σ.toRingHom := by
  apply RingHom.ext
  intro p
  change (Algebra.TensorProduct.congr σ ψ) (p ⊗ₜ[K] (1 : B)) = σ p ⊗ₜ[K] (1 : B)
  simp

/-- Evaluation of the polynomial extension intertwines the two coefficient
automorphisms when evaluation of the polynomial factor intertwines them. -/
theorem polynomialShiftCongr_eval (b : Fin n → B) (σ : P ≃ₐ[K] P) (ψ : B ≃ₐ[K] B)
    (hEval : ∀ p : P, aeval b (σ p) = ψ (aeval b p)) :
    (Algebra.TensorProduct.productMap (aeval b : P →ₐ[K] B) (AlgHom.id K B)).comp
        (Algebra.TensorProduct.congr σ ψ).toAlgHom =
      ψ.toAlgHom.comp (Algebra.TensorProduct.productMap (aeval b : P →ₐ[K] B) (AlgHom.id K B)) := by
  apply Algebra.TensorProduct.ext'
  intro p y
  simp [hEval]

/-- If the polynomial automorphism permutes and scales variables and is
compatible with evaluation, the extended coefficient map permutes and
scales the shifted equations with the same weights. -/
theorem polynomialShiftCongr_equations (b : Fin n → B) (σ : P ≃ₐ[K] P) (ψ : B ≃ₐ[K] B)
    (π : Equiv.Perm (Fin n)) (w : Fin n → K)
    (hσ : ∀ i, σ (X i) = C (w i) * X (π i))
    (hEval : ∀ p : P, aeval b (σ p) = ψ (aeval b p)) (i : Fin n) :
    (Algebra.TensorProduct.congr σ ψ) (polynomialShiftEquations K B b i) =
      algebraMap K D (w i) * polynomialShiftEquations K B b (π i) := by
  have hB : ψ (b i) = algebraMap K B (w i) * b (π i) := by
    simpa only [hσ, map_mul, aeval_C, aeval_X] using (hEval (X i)).symm
  have hScale :
      (1 : P) ⊗ₜ[K] (algebraMap K B (w i) * b (π i)) = C (w i) ⊗ₜ[K] b (π i) := by
    rw [← Algebra.smul_def, ← TensorProduct.smul_tmul]
    simp [Algebra.smul_def]
  change (Algebra.TensorProduct.congr σ ψ)
      ((X i : P) ⊗ₜ[K] (1 : B) - (1 : P) ⊗ₜ[K] b i) =
    (C (w i) ⊗ₜ[K] (1 : B)) * ((X (π i) : P) ⊗ₜ[K] (1 : B) - (1 : P) ⊗ₜ[K] b (π i))
  simp only [map_sub, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    AlgEquiv.coe_toAlgHom, hσ, hB, map_one, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul, hScale]

/-- The quotient comparison is induced by evaluating the polynomial
factor and multiplying in the coefficient algebra. -/
theorem polynomialShiftQuotientIso_hom_mk (b : Fin n → B) (x : D) :
    (polynomialShiftQuotientIso K B b).hom
        (Ideal.Quotient.mk (Ideal.span (Set.range (finEquations (polynomialShiftEquations K B b)))) x) =
      Algebra.TensorProduct.productMap (aeval b : P →ₐ[K] B) (AlgHom.id K B) x := by
  change (aeval b : MvPolynomial (Fin n) B →ₐ[B] B) (polynomialShiftTensorEquiv K B x) = _
  let e := ((aeval b : MvPolynomial (Fin n) B →ₐ[B] B).restrictScalars K).comp
    (polynomialShiftTensorEquiv (n := n) K B).toAlgHom
  have hEval : e = Algebra.TensorProduct.productMap (aeval b : P →ₐ[K] B) (AlgHom.id K B) := by
    apply Algebra.TensorProduct.ext'
    intro p y
    change (aeval b : MvPolynomial (Fin n) B →ₐ[B] B) (polynomialShiftTensorEquiv K B (p ⊗ₜ[K] y)) =
      (aeval b : P →ₐ[K] B) p * y
    rw [polynomialShiftTensorEquiv_tmul, map_smul, smul_eq_mul, mul_comm]
    exact congrArg (· * y) (MvPolynomial.eval₂_eq_eval_map (algebraMap K B) b p).symm
  exact DFunLike.congr_fun hEval x

end QtSelection.Geometry.Koszul
