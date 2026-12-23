import QtSelection.Geometry.Character.SchurTwistedTrace

/-!
# Partition-indexed support of twisted traces

The Schur vanishing test is compatible with the diagram-cardinality index
used for the homogeneous symmetric vectors and Koszul homology coordinates.
-/

noncomputable section

open CategoryTheory

namespace QtSelection.Geometry.Character

open QtSelection.Jack QtSelection.Macdonald
open scoped TauCeti.DominanceOrder

/-- For a commuting weight operator, vanishing of the equivariant Hom
spaces outside a dominance bound implies the same bound on its twisted
trace, expressed in the diagram's degree index. -/
theorem powerSumVectorExpansion_weightedTrace_mem_upperSchurSpan
    {α : Type} [Fintype α] [DecidableEq α] {n N : ℕ}
    (e : Fintype.card α = n) (hN : n ≤ N) (p : n.Partition)
    (V : FDRep QTField (Equiv.Perm α)) (T : Module.End QTField V)
    (hT : ∀ σ, Commute T (V.ρ σ))
    (hHom : ∀ r : n.Partition, ¬p ≤ r →
      Module.finrank QTField
        (hallSchurCharacterRepresentation QTField α (e.le.trans hN) ((partitionDegreeCongr e).symm r) ⟶ V) = 0) :
    powerSumVectorExpansion N (fun r : n.Partition ↦
      (partitionZ r : QTField)⁻¹ * LinearMap.trace QTField V
        (T * V.ρ (Classical.choose (partition_surjective (α := α) ((partitionDegreeCongr e).symm r))))) ∈
      upperSchurSpan hN p := by
  subst n
  let B := hallSchurBasis QTField α hN
  let w := hallTwistedFrobeniusVector QTField α hN V T
  have hw : w ∈ upperSchurSpan hN p := by
    change w ∈ Submodule.span QTField (B '' Set.Ici p)
    apply B.mem_span_image.mpr
    intro r hr
    by_contra hpr
    have h0 : Module.finrank QTField (hallSchurCharacterRepresentation QTField α hN r ⟶ V) = 0 :=
      hHom r hpr
    exact (Finsupp.mem_support_iff.mp hr)
      (hallTwistedFrobeniusVector_schurCoordinate_eq_zero_of_finrank_hom_eq_zero QTField α hN V T hT r h0)
  change hallTwistedFrobeniusVector QTField α hN V T ∈ _ at hw
  rw [hallTwistedFrobeniusVector, Module.Basis.equivFun_symm_apply] at hw
  change powerSumVectorExpansion N (fun r : (Fintype.card α).Partition ↦
    (partitionZ r : QTField)⁻¹ * LinearMap.trace QTField V
      (T * V.ρ (Classical.choose (partition_surjective (α := α) r)))) ∈ upperSchurSpan hN p
  simpa only [powerSumVectorExpansion, parameterFreePowerBasis_apply, frobeniusCoefficients,
    twistedCharacter] using hw

end QtSelection.Geometry.Character
