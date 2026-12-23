import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Descent of a selected subset of a basis

The coefficient comparison in Haiman's Lemma 4.4.11 only requires an
injective map on the coefficients and independence of the generic images.
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

universe u v w z

variable {ι : Type u} {R : Type v} {F : Type w} {M N : Type z}
variable [CommSemiring R] [CommSemiring F] [AddCommMonoid M] [Module R M]
variable [AddCommMonoid N] [Module F N]

/-- If a submodule's generic image is spanned by the selected members of a
basis, then that same selection spans the original submodule. -/
theorem eq_span_basisPart_of_genericSpan (c : R →+* F) (hc : Function.Injective c)
    (b : Module.Basis ι R M) (g : M →+ N) (hg : ∀ a x, g (a • x) = c a • g x)
    (hIndependent : LinearIndependent F (fun i ↦ g (b i)))
    (J : Submodule R M) (s : Set ι) (hSelected : ∀ i ∈ s, b i ∈ J)
    (hSpan : ∀ x ∈ J, g x ∈ Submodule.span F ((fun i ↦ g (b i)) '' s)) :
    J = Submodule.span R (b '' s) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨d, hd, hdEq⟩ := (Finsupp.mem_span_image_iff_linearCombination F).mp (hSpan x hx)
    let d₀ := (b.repr x).mapRange c (map_zero c)
    have hImage : Finsupp.linearCombination F (fun i ↦ g (b i)) d₀ = g x := calc
      _ = (b.repr x).sum (fun i r ↦ c r • g (b i)) := by
        rw [Finsupp.linearCombination_apply]
        exact Finsupp.sum_mapRange_index (fun _ ↦ zero_smul _ _)
      _ = g (Finsupp.linearCombination R b (b.repr x)) := by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, hg]
      _ = g x := congrArg g (b.linearCombination_repr x)
    have hd₀ : d₀ = d := hIndependent (hImage.trans hdEq.symm)
    apply (b.mem_span_image).mpr
    intro i hi
    apply (Finsupp.mem_supported F d).mp hd
    change i ∈ d.support
    rw [← hd₀, Finsupp.mem_support_iff, Finsupp.mapRange_apply]
    exact fun h ↦ (Finsupp.mem_support_iff.mp hi) (hc (h.trans (map_zero c).symm))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact hSelected i hi

end QtSelection.Geometry.Polygraph
