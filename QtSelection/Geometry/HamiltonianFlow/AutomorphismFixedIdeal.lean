import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Maps

/-!
# Fixed points of algebra automorphisms as equations
-/

open Set

namespace QtSelection.Geometry.HamiltonianFlow

variable {K A B ι : Type*} [CommRing K] [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B]

/-- The ideal cutting out the simultaneous fixed points of a family of
automorphisms on the affine scheme. -/
def automorphismFamilyFixedIdeal (τ : ι → A ≃ₐ[K] A) : Ideal A :=
  Ideal.span (range fun y : ι × A ↦ τ y.1 y.2 - y.2)

/-- An algebra-valued point factors through the fixed ideal precisely
when its evaluations are unchanged by the entire family. -/
theorem automorphismFamilyFixedIdeal_le_ker_iff (τ : ι → A ≃ₐ[K] A) (e : A →ₐ[K] B) :
    automorphismFamilyFixedIdeal τ ≤ RingHom.ker e.toRingHom ↔ ∀ i a, e (τ i a) = e a := by
  rw [automorphismFamilyFixedIdeal, Ideal.span_le, range_subset_iff]
  change (∀ j : ι × A, e (τ j.1 j.2 - j.2) = 0) ↔ _
  simp only [Prod.forall, map_sub, sub_eq_zero]

/-- A derivation preserving the automorphism relation modulo the fixed
ideal preserves that ideal. -/
theorem derivation_preserves_automorphismFamilyFixedIdeal_of_commutes_mod
    (τ : ι → A ≃ₐ[K] A) (d : Derivation K A A)
    (h : ∀ i a, d (τ i a) - τ i (d a) ∈ automorphismFamilyFixedIdeal τ) :
    ∀ ⦃a⦄, a ∈ automorphismFamilyFixedIdeal τ → d a ∈ automorphismFamilyFixedIdeal τ := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨⟨i, z⟩, rfl⟩ := hb
    rw [map_sub, ← sub_add_sub_cancel (d (τ i z)) (τ i (d z)) (d z)]
    exact (automorphismFamilyFixedIdeal τ).add_mem (h i z)
      (Ideal.subset_span (mem_range_self (i, d z)))
  | zero => simpa only [map_zero] using (automorphismFamilyFixedIdeal τ).zero_mem
  | add a b _ _ ha hb =>
    simpa only [map_add] using (automorphismFamilyFixedIdeal τ).add_mem ha hb
  | smul c a ha hda =>
    simp only [smul_eq_mul, d.leibniz]
    exact (automorphismFamilyFixedIdeal τ).add_mem
      ((automorphismFamilyFixedIdeal τ).mul_mem_left c hda)
      ((automorphismFamilyFixedIdeal τ).mul_mem_right (d c) ha)

/-- A derivation commuting with an automorphism family preserves its
scheme-theoretic fixed locus. -/
theorem derivation_preserves_automorphismFamilyFixedIdeal
    (τ : ι → A ≃ₐ[K] A) (d : Derivation K A A) (h : ∀ i, Function.Commute d (τ i)) :
    ∀ ⦃a⦄, a ∈ automorphismFamilyFixedIdeal τ → d a ∈ automorphismFamilyFixedIdeal τ := by
  apply derivation_preserves_automorphismFamilyFixedIdeal_of_commutes_mod
  intro i a
  rw [h i a, sub_self]
  exact (automorphismFamilyFixedIdeal τ).zero_mem

end QtSelection.Geometry.HamiltonianFlow
