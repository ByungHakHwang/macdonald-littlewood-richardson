import QtSelection.LR.Horn.Spectra.PluckerTensorAction

/-!
# Adjoint closure and invariant functional extension

The compound and tensor actions commute with adjoints. An invariant
functional on a stable subspace of an adjoint-closed action extends by
orthogonal projection.
-/

noncomputable section

open Matrix
open scoped Matrix InnerProductSpace

namespace QtSelection.LR.Horn

/-- Compound matrices commute with conjugate transpose. -/
theorem pluckerCompoundMatrix_conjTranspose {m : Type*} [LinearOrder m] (r : ℕ)
    (G : Matrix m m ℂ) :
    pluckerCompoundMatrix r Gᴴ = (pluckerCompoundMatrix r G)ᴴ := by
  ext s t
  simp only [pluckerCompoundMatrix, Matrix.of_apply, Matrix.conjTranspose_apply]
  rw [← Matrix.conjTranspose_submatrix, Matrix.det_conjTranspose]

/-- The tensor representation commutes with conjugate transpose. -/
theorem pluckerTensorMatrix_conjTranspose {m ι : Type*} [LinearOrder m] [Fintype ι]
    (r N : ι → ℕ) (G : Matrix m m ℂ) :
    pluckerTensorMatrix r N Gᴴ = (pluckerTensorMatrix r N G)ᴴ := by
  ext x y
  simp only [pluckerTensorMatrix, Matrix.of_apply, Matrix.conjTranspose_apply,
    pluckerCompoundMatrix_conjTranspose]
  exact (map_prod (starRingEnd ℂ) _ _).symm

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- When both members of an adjoint pair preserve a subspace, its
orthogonal projection commutes with the given operator. -/
theorem starProjection_commutes_of_adjoint_stable (W : Submodule ℂ E)
    [W.HasOrthogonalProjection] (T S : E →ₗ[ℂ] E)
    (hAdj : ∀ x y, ⟪x, T y⟫_ℂ = ⟪S x, y⟫_ℂ)
    (hT : ∀ x ∈ W, T x ∈ W) (hS : ∀ x ∈ W, S x ∈ W) (x : E) :
    W.starProjection (T x) = T (W.starProjection x) := by
  apply W.eq_starProjection_of_mem_orthogonal (hT _ (W.orthogonalProjectionOnto x).property)
  rw [← map_sub]
  intro y hy
  rw [hAdj]
  exact W.sub_starProjection_mem_orthogonal x (S y) (hS y hy)

/-- An invariant linear form on a stable subspace extends invariantly
whenever the operators are closed under adjoints. -/
theorem exists_invariant_linearForm_extension (W : Submodule ℂ E) [W.HasOrthogonalProjection]
    (T : ι → E →ₗ[ℂ] E) (adj : ι → ι)
    (hAdj : ∀ i x y, ⟪x, T i y⟫_ℂ = ⟪T (adj i) x, y⟫_ℂ)
    (hW : ∀ i x, x ∈ W → T i x ∈ W) (f : W →ₗ[ℂ] ℂ)
    (hf : ∀ (i : ι) (x : W), f ⟨T i x, hW i x x.property⟩ = f x) :
    ∃ F : E →ₗ[ℂ] ℂ, (∀ x : W, F x = f x) ∧ ∀ i x, F (T i x) = F x := by
  refine ⟨f.comp W.orthogonalProjectionOnto.toLinearMap, ?_, ?_⟩
  · intro x
    change f (W.orthogonalProjectionOnto x) = f x
    rw [W.orthogonalProjectionOnto_mem_subspace_eq_self]
  · intro i x
    have hProjection := starProjection_commutes_of_adjoint_stable W (T i) (T (adj i))
      (hAdj i) (hW i) (hW (adj i)) x
    change f (W.orthogonalProjectionOnto (T i x)) = f (W.orthogonalProjectionOnto x)
    have he : W.orthogonalProjectionOnto (T i x) =
        ⟨T i (W.orthogonalProjectionOnto x), hW i _ (W.orthogonalProjectionOnto x).property⟩ :=
      Subtype.ext hProjection
    rw [he]
    exact hf i (W.orthogonalProjectionOnto x)

end QtSelection.LR.Horn
