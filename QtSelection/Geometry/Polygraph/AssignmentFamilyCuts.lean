import QtSelection.Geometry.Polygraph.LocalizedAssignmentFamilies

/-!
# A single horizontal equation in a family of actual assignment sections
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ : Type*)

local notation "A" => CoordinateRing R ι κ
local notation "q" => Ideal.Quotient.mk (relations R ι κ)

/-- The ideal of the same horizontal-coordinate cut on every section in the family. -/
def assignmentFamilyCutIdeal (s : Set (κ → ι)) (c : ι ⊕ κ) : Ideal A :=
  assignmentFamilyIdeal R ι κ s ⊔ Ideal.span {q (horizontalVariable R ι κ c)}

private theorem assignmentFamilyRelations_ge_relations (s : Set (κ → ι)) :
    relations R ι κ ≤ assignmentFamilyRelations R ι κ s := by
  intro p hp
  exact (mem_assignmentFamilyRelations_iff R ι κ s p).mpr fun f ↦ Ideal.mem_iInf.mp hp f.val

theorem assignmentFamilyRelations_map (s : Set (κ → ι)) :
    (assignmentFamilyRelations R ι κ s).map q = assignmentFamilyIdeal R ι κ s := by
  apply Ideal.comap_injective_of_surjective q Ideal.Quotient.mk_surjective
  have hker : Ideal.comap q ⊥ = relations R ι κ := Ideal.mk_ker
  rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective, hker,
    sup_eq_left.mpr (assignmentFamilyRelations_ge_relations R ι κ s)]
  ext p
  change p ∈ assignmentFamilyRelations R ι κ s ↔ q p ∈ assignmentFamilyIdeal R ι κ s
  rw [mem_assignmentFamilyRelations_iff, assignmentFamilyIdeal, Ideal.mem_iInf]
  rfl

theorem horizontalCoordinateIdeal_map (s : Set (κ → ι)) (c : ι ⊕ κ) :
    (horizontalCoordinateIdeal R ι κ s c).map q = assignmentFamilyCutIdeal R ι κ s c := by
  rw [horizontalCoordinateIdeal, assignmentFamilyCutIdeal, Ideal.map_sup, assignmentFamilyRelations_map,
    Ideal.map_span, Set.image_singleton]

/-- The defining ideal of a horizontal cut is exactly the intersection of its
cut-section kernels, now inside the actual full polygraph ring. -/
theorem mem_assignmentFamilyCutIdeal_iff [DecidableEq ι] (s : Set (κ → ι)) (c : ι ⊕ κ) (a : A) :
    a ∈ assignmentFamilyCutIdeal R ι κ s c ↔
      ∀ f : s, eraseHorizontal R ι {sectionHorizontalLabel ι κ f.val c} (restrict R ι κ f.val a) = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  let J := horizontalCoordinateIdeal R ι κ s c
  have hker : Ideal.comap q ⊥ ≤ J := by
    rw [show Ideal.comap q ⊥ = relations R ι κ from Ideal.mk_ker]
    exact (assignmentFamilyRelations_ge_relations R ι κ s).trans le_sup_left
  rw [← horizontalCoordinateIdeal_map]
  change p ∈ (J.map q).comap q ↔ _
  rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective, sup_eq_left.mpr hker]
  change p ∈ horizontalCoordinateIdeal R ι κ s c ↔ _
  rw [horizontalCoordinateIdeal_eq_iInf_sectionErase, Ideal.mem_iInf]
  rfl

end QtSelection.Geometry.Polygraph
