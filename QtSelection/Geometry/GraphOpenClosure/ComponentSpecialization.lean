import Mathlib.Topology.NoetherianSpace

/-!
# Irreducible components and specialization families
-/

namespace QtSelection.Geometry.GraphOpenClosure

open Set TopologicalSpace

variable {X : Type*} [TopologicalSpace X] [NoetherianSpace X]

/-- Suppose each point of a dense set lies with a distinguished point in an
irreducible subset. If each distinguished point belongs only to the same
irreducible component, the whole space is irreducible. -/
theorem isIrreducible_univ_of_families
    {D P C₀ : Set X} (hD : Dense D) (hC₀ : C₀ ∈ irreducibleComponents X)
    (hP : ∀ p ∈ P, ∀ C ∈ irreducibleComponents X, p ∈ C → C = C₀)
    (hFamily : ∀ x ∈ D, ∃ p ∈ P, ∃ S : Set X,
      IsIrreducible S ∧ x ∈ S ∧ p ∈ S) :
    IsIrreducible (univ : Set X) := by
  have hUnique (C : Set X) (hC : C ∈ irreducibleComponents X) : C = C₀ := by
    let U := (⋃₀ (irreducibleComponents X \ {C}))ᶜ
    have hClosure : closure U = C :=
      closure_sUnion_irreducibleComponents_sdiff_singleton
        NoetherianSpace.finite_irreducibleComponents C hC
    have hOpen : IsOpen U := by
      dsimp [U]
      rw [sUnion_eq_biUnion, isOpen_compl_iff]
      exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
        fun C' hC' ↦ isClosed_of_mem_irreducibleComponents C' hC'.1
    have hNonempty : U.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, closure_empty] at hClosure
      exact hC.1.nonempty.ne_empty hClosure.symm
    obtain ⟨x, hxU, hxD⟩ := hD.inter_open_nonempty U hOpen hNonempty
    obtain ⟨p, hpP, S, hS, hxS, hpS⟩ := hFamily x hxD
    obtain ⟨C', hC', hSC'⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible S hS
    have hEq : C' = C := by
      by_contra hne
      exact hxU (mem_sUnion_of_mem (hSC' hxS) ⟨hC', hne⟩)
    exact hEq.symm.trans (hP p hpP C' hC' (hSC' hpS))
  have hAll : C₀ = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    rw [← hUnique (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x)]
    exact mem_irreducibleComponent
  simpa only [← hAll] using hC₀.1

end QtSelection.Geometry.GraphOpenClosure
