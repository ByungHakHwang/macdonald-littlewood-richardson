import QtSelection.Geometry.Character.PairingProducts

/-!
# Tensoring signed orbit identities and comparing pairings

The product of two coefficient-weighted orbit sums gives the tensor product
of their functional identities. An identity between two vector-valued
functionals with a nonzero common value determines a nonzero scalar ratio.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Column

section Tensor

variable {K A B G H : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  [Fintype G] [Fintype H]

/-- The tensor of two signed orbit identities is the orbit identity for the
independent pair of actions. -/
theorem tensorOrbit_eq_tensorProductFunctional_smul
    (ρ₁ : G → A →ₗ[K] A) (ρ₂ : H → B →ₗ[K] B) (s₁ : G → K) (s₂ : H → K)
    (τ₁ : A →ₗ[K] K) (τ₂ : B →ₗ[K] K) (δ₁ : A) (δ₂ : B)
    (h₁ : ∀ x, (∑ g : G, s₁ g • ρ₁ g x) = τ₁ x • δ₁)
    (h₂ : ∀ y, (∑ h : H, s₂ h • ρ₂ h y) = τ₂ y • δ₂) (z : A ⊗[K] B) :
    (∑ p : G × H, (s₁ p.1 * s₂ p.2) • TensorProduct.map (ρ₁ p.1) (ρ₂ p.2) z) =
      tensorProductFunctional τ₁ τ₂ z • (δ₁ ⊗ₜ[K] δ₂) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, smul_add, Finset.sum_add_distrib, hx, hy, add_smul]
  | tmul x y =>
    rw [Fintype.sum_prod_type, tensorProductFunctional_tmul]
    simp only [TensorProduct.map_tmul]
    calc
      _ = (∑ g : G, s₁ g • ρ₁ g x) ⊗ₜ[K] (∑ h : H, s₂ h • ρ₂ h y) := by
        rw [TensorProduct.sum_tmul]
        simp_rw [TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul]
      _ = _ := by rw [h₁, h₂, TensorProduct.smul_tmul_smul]

end Tensor

section Compare

variable {K W T : Type*} [Field K] [AddCommGroup W] [Module K W]
  [CommRing T] [Algebra K T]

/-- Comparing the two scalar coefficients of a fixed vector-valued linear map
preserves perfection if one coefficient is perfect and one common value is nonzero. -/
theorem splittingProductPairing_bijective_of_smul_eq
    (τ η : T →ₗ[K] K) (u v : W) (x₀ : T) (hv : v ≠ 0) (hη₀ : η x₀ ≠ 0)
    (h : ∀ x, τ x • u = η x • v)
    (hη : Function.Bijective (splittingProductPairing η)) :
    Function.Bijective (splittingProductPairing τ) := by
  have h₀ := h x₀
  have hu₀ : τ x₀ • u ≠ 0 := by rw [h₀]; exact smul_ne_zero hη₀ hv
  have hu : u ≠ 0 := fun hz ↦ hu₀ (by rw [hz, smul_zero])
  have hτ₀ : τ x₀ ≠ 0 := fun hz ↦ hu₀ (by rw [hz, zero_smul])
  let c := τ x₀ / η x₀
  have hc : c ≠ 0 := div_ne_zero hτ₀ hη₀
  have hEq : τ = c • η := by
    apply LinearMap.ext
    intro x
    change τ x = (τ x₀ / η x₀) * η x
    apply mul_left_cancel₀ hη₀
    calc
      η x₀ * τ x = τ x₀ * η x := by
        apply smul_left_injective K hu
        change (η x₀ * τ x) • u = (τ x₀ * η x) • u
        rw [← smul_smul, h, smul_comm (η x₀) (η x) v, ← h₀, smul_smul, mul_comm (η x) (τ x₀)]
      _ = η x₀ * ((τ x₀ / η x₀) * η x) := by
        rw [← mul_assoc, mul_comm (η x₀) (τ x₀ / η x₀), div_mul_cancel₀ _ hη₀]
  have hScale : splittingProductPairing τ =
      (LinearEquiv.smulOfNeZero K (Module.Dual K T) c hc : Module.Dual K T ≃ₗ[K] Module.Dual K T).toLinearMap.comp
        (splittingProductPairing η) := by
    ext a b
    rw [hEq, splittingProductPairing_apply]
    rfl
  rw [hScale]
  exact (LinearEquiv.smulOfNeZero K (Module.Dual K T) c hc).bijective.comp hη

end Compare

end QtSelection.Geometry.Character
