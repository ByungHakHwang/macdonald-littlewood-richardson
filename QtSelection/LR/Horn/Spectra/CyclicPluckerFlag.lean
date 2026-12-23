import QtSelection.LR.Horn.Spectra.AdjointSemisimplicity
import QtSelection.LR.Horn.Spectra.FlagPluckerSemiInvariant

/-!
# The cyclic flag representation in Plücker coordinates

All repeated prefixes of one full frame form a single orbit of the
tensor of standard prefixes. Its complex span is an actual finite
dimensional adjoint-compatible representation.
-/

noncomputable section

open scoped Matrix InnerProductSpace

namespace QtSelection.LR.Horn

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private abbrev Tensor (n : ℕ) (r N : ι → ℕ) := EuclideanSpace ℂ (PluckerTensorIndex (Fin n) r N)

/-- The Euclidean representation with the compound tensor action. -/
def pluckerTensorRepresentation (r N : ι → ℕ) : Representation ℂ (Mat n) (Tensor n r N) :=
  (Matrix.toLpLinAlgEquiv 2).toAlgHom.toMonoidHom.comp
    { toFun := pluckerTensorMatrix r N
      map_one' := pluckerTensorMatrix_one r N
      map_mul' := pluckerTensorMatrix_mul r N }

theorem pluckerTensorRepresentation_adjoint (r N : ι → ℕ) (G : Mat n) (x y : Tensor n r N) :
    ⟪x,pluckerTensorRepresentation r N G y⟫_ℂ = ⟪pluckerTensorRepresentation r N Gᴴ x,y⟫_ℂ := by
  change ⟪x,(pluckerTensorMatrix r N G).toEuclideanLin y⟫_ℂ =
    ⟪(pluckerTensorMatrix r N Gᴴ).toEuclideanLin x,y⟫_ℂ
  rw [pluckerTensorMatrix_conjTranspose, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact (LinearMap.adjoint_inner_left _ y x).symm

/-- The coordinates obtained by taking every indicated prefix inside
one common frame. -/
def cyclicPluckerFlagVector {r : ι → ℕ} (h : ∀ s, r s ≤ n) (N : ι → ℕ) (G : Mat n) : Tensor n r N :=
  WithLp.toLp 2 (flagPrefixTensor h N (fun _ ↦ G))

theorem pluckerTensorRepresentation_cyclicPluckerFlagVector {r : ι → ℕ} (h : ∀ s, r s ≤ n) (N : ι → ℕ)
    (G H : Mat n) : pluckerTensorRepresentation r N G (cyclicPluckerFlagVector h N H) =
      cyclicPluckerFlagVector h N (G*H) := by
  change WithLp.toLp 2 (pluckerTensorMatrix r N G *ᵥ flagPrefixTensor h N (fun _ ↦ H)) = _
  congr 1
  simp only [flagPrefixTensor, flagPrefixFrame_mul_left, pluckerTensorMatrix_mulVec]

/-- The actual subrepresentation spanned by all full frames, with
their repeated Plücker prefixes. -/
def cyclicPluckerFlagSpan {r : ι → ℕ} (h : ∀ s, r s ≤ n) (N : ι → ℕ) :
    Subrepresentation (pluckerTensorRepresentation (n := n) r N) where
  toSubmodule := Submodule.span ℂ (Set.range (cyclicPluckerFlagVector h N))
  apply_mem_toSubmodule := by
    intro G x hx
    have hLe : Submodule.span ℂ (Set.range (cyclicPluckerFlagVector h N)) ≤
        (Submodule.span ℂ (Set.range (cyclicPluckerFlagVector h N))).comap (pluckerTensorRepresentation r N G) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨H,rfl⟩
      change pluckerTensorRepresentation r N G (cyclicPluckerFlagVector h N H) ∈
        Submodule.span ℂ (Set.range (cyclicPluckerFlagVector h N))
      rw [pluckerTensorRepresentation_cyclicPluckerFlagVector]
      exact Submodule.subset_span ⟨G*H,rfl⟩
    exact hLe hx

end QtSelection.LR.Horn
