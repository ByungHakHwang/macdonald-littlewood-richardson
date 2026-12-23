import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Common bases transported along a coefficient-ring equivalence
-/

noncomputable section

namespace QtSelection.Algebra

variable {R S M N β : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
variable (e : R ≃+* S)

local instance : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
local instance : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv e.symm
local instance : RingHomSurjective e.toRingHom := ⟨e.surjective⟩

variable (f : M ≃ₛₗ[e.toRingHom] N) (b : Module.Basis β R M)

/-- Renaming the scalars and applying a semilinear equivalence preserves a basis. -/
def transportBasis : Module.Basis β S N := by
  have hInd : LinearIndependent S (f ∘ b) :=
    b.linearIndependent.map_of_surjective_injectiveₛ e f.toAddEquiv.toAddMonoidHom
      e.surjective f.injective f.map_smul'
  refine Module.Basis.mk hInd ?_
  rw [Set.range_comp]
  have h := Submodule.map_span f.toLinearMap (Set.range b)
  rw [b.span_eq] at h
  calc
    (⊤ : Submodule S N) ≤ (⊤ : Submodule R M).map f.toLinearMap := by
      intro x _
      exact ⟨f.symm x, Submodule.mem_top, f.apply_symm_apply x⟩
    _ = _ := h

@[simp]
theorem transportBasis_apply (i : β) : transportBasis e f b i = f (b i) := by
  simp [transportBasis]

/-- The same selected indices generate the image of every compatible submodule. -/
theorem map_span_eq_span_transportBasis (s : Set β) :
    (Submodule.span R (b '' s)).map f.toLinearMap =
      Submodule.span S (transportBasis e f b '' s) := by
  rw [Submodule.map_span, Set.image_image]
  congr 1
  apply Set.image_congr
  intro i _
  exact (transportBasis_apply e f b i).symm

end QtSelection.Algebra
