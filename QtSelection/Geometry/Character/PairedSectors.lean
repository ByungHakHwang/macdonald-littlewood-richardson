import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Lagrangian subspaces of two perfectly paired sectors
-/

namespace QtSelection.Geometry.Character

open Module

variable {K L U : Type*} [Field K] [AddCommGroup L] [Module K L]
  [AddCommGroup U] [Module K U]

/-- The lower component of a subspace in a pair of sectors. -/
def lowerSector (W : Submodule K (L × U)) : Submodule K L :=
  W.comap (LinearMap.inl K L U)

/-- The upper component of a subspace in a pair of sectors. -/
def upperSector (W : Submodule K (L × U)) : Submodule K U :=
  W.comap (LinearMap.inr K L U)

/-- The pairing identifies the upper sector of a split self-orthogonal subspace
with the annihilator of its lower sector. -/
theorem upperSector_eq_dualAnnihilator (W : Submodule K (L × U))
    (B : LinearMap.BilinForm K (L × U)) (e : U ≃ₗ[K] Module.Dual K L)
    (hW : W = B.orthogonal W)
    (hLower : ∀ w ∈ W, (w.1, 0) ∈ W)
    (hUpperIso : ∀ u u' : U, B (0, u) (0, u') = 0)
    (hPair : ∀ (u : U) (l : L), e u l = B (l, 0) (0, u)) :
    upperSector W = (lowerSector W).dualAnnihilator.comap e.toLinearMap := by
  ext u
  change (0, u) ∈ W ↔ e u ∈ (lowerSector W).dualAnnihilator
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro hu l hl
    rw [hPair]
    exact (B.mem_orthogonal_iff.mp (hW.le hu)) (l, 0) hl
  · intro hu
    apply hW.ge
    apply B.mem_orthogonal_iff.mpr
    intro w hw
    have hSplit : w = (w.1, 0) + (0, w.2) := by simp
    calc
      B w (0, u) = B (w.1, 0) (0, u) + B (0, w.2) (0, u) := by
        conv_lhs => rw [hSplit]
        rw [map_add, LinearMap.add_apply]
      _ = 0 := by rw [← hPair, hu w.1 (hLower w hw), hUpperIso, add_zero]

/-- The two Lagrangian sector dimensions sum to the dimension of the ambient
lower sector. The upper dimension is therefore its lower codimension. -/
theorem finrank_lowerSector_add_upperSector [FiniteDimensional K L]
    (W : Submodule K (L × U)) (B : LinearMap.BilinForm K (L × U))
    (e : U ≃ₗ[K] Module.Dual K L)
    (hW : W = B.orthogonal W)
    (hLower : ∀ w ∈ W, (w.1, 0) ∈ W)
    (hUpperIso : ∀ u u' : U, B (0, u) (0, u') = 0)
    (hPair : ∀ (u : U) (l : L), e u l = B (l, 0) (0, u)) :
    finrank K (lowerSector W) + finrank K (upperSector W) = finrank K L := by
  rw [upperSector_eq_dualAnnihilator W B e hW hLower hUpperIso hPair]
  rw [(LinearEquiv.ofSubmodule' e (lowerSector W).dualAnnihilator).finrank_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

/-- The duals of the sector quotients have the two multiplicities used in the
conormal Euler product. -/
theorem conormal_sector_finranks [FiniteDimensional K L]
    (W : Submodule K (L × U)) (B : LinearMap.BilinForm K (L × U))
    (e : U ≃ₗ[K] Module.Dual K L)
    (hW : W = B.orthogonal W)
    (hLower : ∀ w ∈ W, (w.1, 0) ∈ W)
    (hUpperIso : ∀ u u' : U, B (0, u) (0, u') = 0)
    (hPair : ∀ (u : U) (l : L), e u l = B (l, 0) (0, u)) :
    finrank K (Module.Dual K (L ⧸ lowerSector W)) =
        finrank K L - finrank K (lowerSector W) ∧
      finrank K (Module.Dual K (U ⧸ upperSector W)) =
        finrank K (lowerSector W) := by
  let : FiniteDimensional K U := LinearEquiv.finiteDimensional e.symm
  have hTotal : finrank K U = finrank K L :=
    e.finrank_eq.trans Subspace.dual_finrank_eq
  have hSum := finrank_lowerSector_add_upperSector W B e hW hLower hUpperIso hPair
  rw [Subspace.dual_finrank_eq, Subspace.dual_finrank_eq,
    Submodule.finrank_quotient, Submodule.finrank_quotient, hTotal]
  exact ⟨rfl, (Nat.eq_sub_of_add_eq hSum).symm⟩

end QtSelection.Geometry.Character
