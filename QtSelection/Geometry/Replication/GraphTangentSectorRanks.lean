import QtSelection.Geometry.Replication.GraphTangentResidues

/-!
# Graph tangent replication from the weight decomposition
-/

noncomputable section

universe u

namespace QtSelection.Geometry.Replication

open MonomialTangent

variable (K : Type u) [Field K] [CharZero K] {n m N : ℕ}
variable (D : Role → YoungDiagram) (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)
variable (hN : 0 < N)

local notation "Dₙ" => (fun j ↦ stretch N (D j))
local notation "T" => DiagramTangentFamily K D
local notation "Tₙ" => DiagramTangentFamily K Dₙ

/-- The actual tangent at a horizontal stretch is the direct sum of all
residues once the original tangent is spanned by its weight spaces and the
two tangent dimensions have the expected ratio. -/
theorem replicatedTangentSubspace_eq_of_graph_weight_span (V : Submodule K T) (W : Submodule K Tₙ)
    (hV : ∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ)
    (hW : ∀ ψ, ψ ∈ W ↔ GlobalGraphTangentLifts K Dₙ (Nat.mul_pos hN hn) (Nat.mul_pos hN hm)
      (h.stretch N) ψ)
    (hSpan : V = Submodule.span K {φ | φ ∈ V ∧ ∃ u v : ℤ, φ ∈ tangentFamilySector K D u v})
    (hDim : Module.finrank K W = N * Module.finrank K V) :
    replicatedTangentSubspace K D hN V = W := by
  let hFinite (j : Role) := finiteDimensional_monomialTangent K (stretch N (D j))
  let hFiniteFamily : Module.Finite K Tₙ := Module.Finite.pi
  let hNoeth : IsNoetherian K Tₙ := isNoetherian_of_isNoetherianRing_of_finite K Tₙ
  let hFiniteW : Module.Finite K W := Module.Finite.of_injective W.subtype W.subtype_injective
  refine Submodule.eq_of_le_of_finrank_eq (K := K) (V := Tₙ)
    (S₁ := replicatedTangentSubspace K D hN V) (S₂ := W) ?_ ?_
  · apply replicatedTangentSubspace_le_of_residue K D hN V W
    intro r φ hφ
    let L : T →ₗ[K] Tₙ := (tangentFamilyResidueEquiv K D hN).toLinearMap.comp
      (LinearMap.single K (fun _ : Fin N ↦ T) r)
    have hLe : V ≤ W.comap L := by
      rw [hSpan]
      apply Submodule.span_le.mpr
      rintro ψ ⟨hψ, u, v, hHom⟩
      exact (hW _).mpr (GlobalGraphTangentLifts.horizontalResidue K D hn hm h hN r u v
        ((hV ψ).mp hψ) hHom)
    exact hLe hφ
  · exact (finrank_replicatedTangentSubspace K D hN V).trans hDim.symm

end QtSelection.Geometry.Replication
