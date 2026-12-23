import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.DistinctOpen

/-!
# Restricting cross-block separation to a prefix
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S]

private theorem orderedCoordinateDifference_mem_firstBlock_iff {n m : ℕ}
    (x : orderedPointSpace S (n + m)) (i j : OrderedLabel.{u} n) (b : Bool) :
    orderedCoordinateDifference S i j b ∈ (orderedFirstBlockMap S n m x).asIdeal ↔
      orderedCoordinateDifference S ⟨Fin.castAdd m i.down⟩ ⟨Fin.castAdd m j.down⟩ b ∈ x.asIdeal := by
  let f : OrderedCoordinateRing S n →ₐ[S] OrderedCoordinateRing S (n + m) := MvPolynomial.rename (R := S)
    (fun k : OrderedLabel.{u} n × Bool ↦ (⟨Fin.castAdd m k.1.down⟩, k.2))
  change f (orderedCoordinateDifference S i j b) ∈ x.asIdeal ↔ _
  simp only [f, orderedCoordinateDifference, map_sub, MvPolynomial.rename_X]

/-- Removing the last coordinate retains separation between the remaining
labels of the second block and the labels in the first block. -/
theorem orderedBlocksSeparatedOpen_le_prefix_preimage (n m : ℕ) :
    orderedBlocksSeparatedOpen S n (m + 1) ≤
      (orderedFirstBlockMap S (n + m) 1) ⁻¹ᵁ orderedBlocksSeparatedOpen S n m := by
  intro x hx
  apply (mem_orderedBlocksSeparatedOpen_iff S _).mpr
  intro i j
  have hLeft : Fin.castAdd 1 (Fin.castAdd m i.down) = Fin.castAdd (m + 1) i.down := Fin.ext rfl
  have hRight : Fin.castAdd 1 (Fin.natAdd n j.down) =
      Fin.natAdd n (Fin.castAdd 1 j.down) := Fin.ext rfl
  have h (b : Bool) :
      orderedCrossDifference S i j b ∈ (orderedFirstBlockMap S (n + m) 1 x).asIdeal ↔
        orderedCrossDifference S i ⟨Fin.castAdd 1 j.down⟩ b ∈ x.asIdeal := by
    change orderedCoordinateDifference S ⟨Fin.castAdd m i.down⟩ ⟨Fin.natAdd n j.down⟩ b ∈ _ ↔ _
    rw [orderedCoordinateDifference_mem_firstBlock_iff, hLeft, hRight]
    rfl
  exact Or.imp (mt (h false).mp) (mt (h true).mp)
    ((mem_orderedBlocksSeparatedOpen_iff S x).mp hx i ⟨Fin.castAdd 1 j.down⟩)

end QtSelection.Geometry.MonomialChart.Atlas
