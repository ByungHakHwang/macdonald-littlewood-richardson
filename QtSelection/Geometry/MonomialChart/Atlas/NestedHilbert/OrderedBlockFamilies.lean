import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedIncidenceField
import QtSelection.Geometry.AffineFamily.Containment

/-!
# Block containment for geometric ordered nested families
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

private theorem ideal_le_of_inf_le_of_isCoprime {R : Type*} [CommRing R]
    {I J K : Ideal R} (h : I ⊓ J ≤ K) (hc : IsCoprime K J) : I ≤ K := by
  have ht : (1 : R) ∈ K ⊔ J := hc.sup_eq ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp ht
  intro z hz
  rw [← mul_one z, ← he, mul_add]
  exact K.add_mem (K.mul_mem_left _ ha) (h ⟨I.mul_mem_right _ hz, J.mul_mem_left _ hb⟩)

/-- For a nested flag split across the same disjoint supports, the unchanged
block is equal and the distinguished block is a smaller nested flag. -/
theorem nested_ideals_block_containment {K : Type u} [Field K] {n a b : ℕ}
    (F₁ : AffineFamily PlaneVar K n) (G₁ : AffineFamily PlaneVar K a)
    (F₂ : AffineFamily PlaneVar K n) (G₂ : AffineFamily PlaneVar K b)
    (h₁ : IsCoprime F₁.ideal G₂.ideal) (h₂ : IsCoprime G₁.ideal F₂.ideal)
    (h : F₂.ideal ⊓ G₂.ideal ≤ F₁.ideal ⊓ G₁.ideal) :
    F₁ = F₂ ∧ G₂.ideal ≤ G₁.ideal := by
  refine ⟨(F₂.eq_of_ideal_le F₁ (ideal_le_of_inf_le_of_isCoprime
    (h.trans inf_le_left) h₁)).symm, ?_⟩
  exact ideal_le_of_inf_le_of_isCoprime
    ((show G₂.ideal ⊓ F₂.ideal ≤ F₂.ideal ⊓ G₂.ideal by rw [inf_comm]).trans (h.trans inf_le_right)) h₂

variable (S : Type u) [CommRing S] [Algebra ℚ S]
variable {K : Type u} [Field K] [IsAlgClosed K] [Algebra S K]
variable {n k : ℕ} (hn : 0 < n)


end QtSelection.Geometry.MonomialChart.Atlas
