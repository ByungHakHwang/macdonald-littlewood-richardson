module

public import Mathlib.Topology.KrullDimension

/-!
# Krull dimension on open covers
-/

public section

open Order Set TopologicalSpace

namespace QtSelection.Geometry.Punctual

/-- The Krull dimension of a space is the supremum of the dimensions of any
open-embedding cover. Every irreducible closed subset meets some chart, and its
intersection with that chart has the same coheight. -/
theorem topologicalKrullDim_eq_iSup_of_openCover {X ι : Type*} [TopologicalSpace X]
    {U : ι → Type*} [∀ i, TopologicalSpace (U i)] (f : ∀ i, U i → X)
    (hopen : ∀ i, Topology.IsOpenEmbedding (f i))
    (hcover : ∀ x : X, ∃ i, ∃ u : U i, f i u = x) :
    topologicalKrullDim X = ⨆ i, topologicalKrullDim (U i) := by
  apply le_antisymm ?_ (iSup_le fun i ↦ (hopen i).isInducing.topologicalKrullDim_le)
  rw [topologicalKrullDim, krullDim_eq_iSup_coheight]
  refine iSup_le fun Z ↦ ?_
  obtain ⟨x, hx⟩ := Z.isIrreducible.nonempty
  obtain ⟨i, u, hu⟩ := hcover x
  have hne : ((Z : Set X) ∩ Set.range (f i)).Nonempty := ⟨x, hx, u, hu⟩
  let Z' : IrreducibleCloseds (U i) :=
    ⟨f i ⁻¹' (Z : Set X), Z.isIrreducible.preimage (hopen i) hne,
      Z.isClosed.preimage (hopen i).continuous⟩
  have hZ : IrreducibleCloseds.map (f i) (hopen i).continuous Z' = Z := by
    apply IrreducibleCloseds.ext
    rw [IrreducibleCloseds.coe_map]
    exact closure_image_preimage_of_isPreirreducible (f i) (hopen i).isOpenMap
      Z ⟨u, show f i u ∈ Z from hu.symm ▸ hx⟩ Z.isIrreducible.isPreirreducible Z.isClosed
  have hd : (↑(Order.coheight Z') : WithBot ℕ∞) ≤ topologicalKrullDim (U i) := by
    rw [topologicalKrullDim, krullDim_eq_iSup_coheight]
    exact le_iSup (fun y : IrreducibleCloseds (U i) ↦ (↑(Order.coheight y) : WithBot ℕ∞)) Z'
  rw [← hZ, (hopen i).coheight_map]
  exact hd.trans (le_iSup (fun i ↦ topologicalKrullDim (U i)) i)

end QtSelection.Geometry.Punctual
