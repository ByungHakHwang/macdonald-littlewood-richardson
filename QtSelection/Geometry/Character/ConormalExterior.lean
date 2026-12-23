import QtSelection.Geometry.Character.ExteriorTrace
import QtSelection.Macdonald.EulerNormalization.ConormalProduct

/-!
# Conormal exterior character

The alternating exterior character of a diagonal torus operator is the
product of its weight binomials. The conormal weight multiplicities give
the corresponding hook-indexed product.
-/

noncomputable section

namespace QtSelection.Geometry.Character

section Diagonal

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]

/-- In an eigenbasis the alternating exterior trace is the product of the weight binomials. -/
theorem alternating_exteriorTrace_eq_prod_of_basis_eigenvectors
    (b : Module.Basis ι R M) (f : M →ₗ[R] M) (w : ι → R)
    (hf : ∀ i, f (b i) = w i • b i) :
    (∑ r ∈ Finset.range (Fintype.card ι + 1),
      (-1 : R) ^ r * LinearMap.trace R (⋀[R]^r M) (exteriorPower.map r f)) =
      ∏ i, (1 - w i) := by
  classical
  let iFin := Fintype.equivFin ι
  let : LinearOrder ι := LinearOrder.lift' iFin iFin.injective
  have hmat : LinearMap.toMatrix b b f = Matrix.diagonal w := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply, hf j, map_smul, Finsupp.smul_apply,
      Module.Basis.repr_self_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp
    · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij, smul_zero]
  rw [alternating_exteriorTrace_eq_det b f, hmat, ← Matrix.diagonal_one',
    Matrix.diagonal_sub, Matrix.det_diagonal]
  rfl

end Diagonal

/-- A basis index for each positive or negative conormal weight occurrence. -/
abbrev ConormalWeightIndex (H : Finset Hook) (m d : Hook → ℕ) :=
  Σ h : ↥H, Fin (m h.val - d h.val) ⊕ Fin (d h.val)

/-- The torus eigenvalue on the conormal basis indexed by hook and occurrence. -/
def conormalWeight (H : Finset Hook) (m d : Hook → ℕ)
    (i : ConormalWeightIndex H m d) : QTField :=
  match i with
  | ⟨h, .inl _⟩ => qParameter ^ (h.val.1 + 1) * tParameter ^ h.val.2
  | ⟨h, .inr _⟩ => qParameter ^ (-(h.val.1 : ℤ)) * tParameter ^ (-((h.val.2 + 1 : ℕ) : ℤ))

end QtSelection.Geometry.Character
