import QtSelection.LR.Horn.Spectra.SchubertFlagFrames

/-!
# Dimension and inclusion of coordinate flag steps

The subspace supported on a finite index set has the same rank as that
index set and its intersections are given by intersections of indices.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n : ℕ}

/-- Restrict a vector supported on `s` to its chosen coordinates. -/
def flagCoordinateSubspaceEquiv (s : Finset (Fin n)) :
    flagCoordinateSubspace s ≃ₗ[ℂ] (s → ℂ) where
  toFun x i := x.val i.val
  invFun f := ⟨fun i ↦ if hi : i ∈ s then f ⟨i, hi⟩ else 0,
    (mem_flagCoordinateSubspace _ _).mpr (fun i hi ↦ by simp [hi])⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change (if hi : i ∈ s then x.val i else 0) = x.val i
    split
    · rfl
    · exact ((mem_flagCoordinateSubspace _ _).mp x.property _ ‹i ∉ s›).symm
  right_inv f := by
    funext i
    change (if hi : i.val ∈ s then f ⟨i.val, hi⟩ else 0) = f i
    rw [dite_eq_left i.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem finrank_flagCoordinateSubspace (s : Finset (Fin n)) :
    Module.finrank ℂ (flagCoordinateSubspace s) = s.card := by
  rw [(flagCoordinateSubspaceEquiv s).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

theorem flagCoordinateSubspace_mono {s t : Finset (Fin n)} (h : s ⊆ t) :
    flagCoordinateSubspace s ≤ flagCoordinateSubspace t := by
  intro x hx
  exact (mem_flagCoordinateSubspace _ _).mpr (fun i hi ↦
    (mem_flagCoordinateSubspace _ _).mp hx i (fun his ↦ hi (h his)))

@[simp] theorem flagCoordinateSubspace_inf (s t : Finset (Fin n)) :
    flagCoordinateSubspace s ⊓ flagCoordinateSubspace t = flagCoordinateSubspace (s ∩ t) := by
  ext x
  simp only [Submodule.mem_inf, mem_flagCoordinateSubspace, Finset.mem_inter, not_and_or]
  exact ⟨fun h i hi ↦ hi.elim (h.1 i) (h.2 i),
    fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), fun i hi ↦ h i (Or.inr hi)⟩⟩

/-- The coordinate subspace of a selected set is spanned by its unit
coordinate vectors. -/
theorem flagCoordinateSubspace_eq_span (s : Finset (Fin n)) :
    flagCoordinateSubspace s = Submodule.span ℂ (Pi.basisFun ℂ (Fin n) '' (s : Set (Fin n))) := by
  ext v
  rw [mem_flagCoordinateSubspace, (Pi.basisFun ℂ (Fin n)).mem_span_image]
  constructor
  · intro h i hi
    by_contra! his
    have hv := Finsupp.mem_support_iff.mp hi
    exact hv (by simpa using h i his)
  · intro h i hi
    by_contra! hn
    have hs : i ∈ ((Pi.basisFun ℂ (Fin n)).repr v).support := by
      exact Finsupp.mem_support_iff.mpr (by simpa using hn)
    exact hi (h hs)

end QtSelection.LR.Horn
