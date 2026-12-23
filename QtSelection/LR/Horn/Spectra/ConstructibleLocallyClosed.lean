import Mathlib.Topology.Constructible

/-!
# Locally closed decomposition of a constructible set

Finite unions of locally closed sets form a Boolean algebra of subsets.
In particular they contain every constructible set.
-/

noncomputable section

open Set Topology

namespace QtSelection.LR.Horn

variable {X : Type*} [TopologicalSpace X]

private def HasLocallyClosedCover (S : Set X) : Prop :=
  ∃ T : Finset (Set X), (∀ t ∈ T, IsLocallyClosed t) ∧ S = ⋃ t ∈ T, t

private theorem hasLocallyClosedCover_single {S : Set X} (hS : IsLocallyClosed S) :
    HasLocallyClosedCover S :=
  ⟨{S}, by simpa using hS, by simp⟩

private theorem hasLocallyClosedCover_union {S T : Set X}
    (hS : HasLocallyClosedCover S) (hT : HasLocallyClosedCover T) :
    HasLocallyClosedCover (S ∪ T) := by
  classical
  obtain ⟨A, hA, rfl⟩ := hS
  obtain ⟨B, hB, rfl⟩ := hT
  refine ⟨A ∪ B, ?_, ?_⟩
  · intro W hW
    exact (Finset.mem_union.mp hW).elim (hA W) (hB W)
  · ext x
    simp only [mem_union, mem_iUnion, Finset.mem_union]
    aesop

private theorem hasLocallyClosedCover_inter {S T : Set X}
    (hS : HasLocallyClosedCover S) (hT : HasLocallyClosedCover T) :
    HasLocallyClosedCover (S ∩ T) := by
  classical
  obtain ⟨A, hA, rfl⟩ := hS
  obtain ⟨B, hB, rfl⟩ := hT
  refine ⟨(A ×ˢ B).image (fun xy ↦ xy.1 ∩ xy.2), ?_, ?_⟩
  · intro W hW
    obtain ⟨⟨a, b⟩, h, rfl⟩ := Finset.mem_image.mp hW
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp h
    exact (hA a ha).inter (hB b hb)
  · ext x
    simp only [mem_inter_iff, mem_iUnion, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨a, ha, hxa⟩, ⟨b, hb, hxb⟩⟩
      exact ⟨a ∩ b, ⟨(a, b), ⟨ha, hb⟩, rfl⟩, hxa, hxb⟩
    · rintro ⟨_, ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, hxa, hxb⟩
      exact ⟨⟨a, ha, hxa⟩, ⟨b, hb, hxb⟩⟩

private theorem hasLocallyClosedCover_compl_of_isLocallyClosed {S : Set X}
    (hS : IsLocallyClosed S) : HasLocallyClosedCover Sᶜ := by
  obtain ⟨U, Z, hU, hZ, rfl⟩ := hS
  rw [compl_inter]
  exact hasLocallyClosedCover_union (hasLocallyClosedCover_single hU.isClosed_compl.isLocallyClosed)
    (hasLocallyClosedCover_single hZ.isOpen_compl.isLocallyClosed)

private theorem hasLocallyClosedCover_compl {S : Set X} (hS : HasLocallyClosedCover S) :
    HasLocallyClosedCover Sᶜ := by
  classical
  obtain ⟨A, hA, rfl⟩ := hS
  induction A using Finset.induction_on with
  | empty => simpa using hasLocallyClosedCover_single (X := X) isOpen_univ.isLocallyClosed
  | insert a A ha ih =>
    have hEq : (⋃ t ∈ insert a A, t) = a ∪ ⋃ t ∈ A, t := by
      ext x
      simp only [mem_iUnion, Finset.mem_insert, mem_union]
      aesop
    rw [hEq, compl_union]
    exact hasLocallyClosedCover_inter
      (hasLocallyClosedCover_compl_of_isLocallyClosed (hA a (Finset.mem_insert_self a A)))
      (ih fun t ht ↦ hA t (Finset.mem_insert_of_mem ht))

/-- A constructible set is a finite union of locally closed sets. -/
theorem exists_finset_locallyClosed_union_of_isConstructible {S : Set X} (hS : IsConstructible S) :
    ∃ T : Finset (Set X), (∀ t ∈ T, IsLocallyClosed t) ∧ S = ⋃ t ∈ T, t := by
  change HasLocallyClosedCover S
  induction hS using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ => exact hasLocallyClosedCover_single hU.isLocallyClosed
  | union _ _ _ _ hp hq => exact hasLocallyClosedCover_union hp hq
  | compl _ _ hp => exact hasLocallyClosedCover_compl hp

end QtSelection.LR.Horn
