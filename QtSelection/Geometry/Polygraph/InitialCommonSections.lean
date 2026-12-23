import QtSelection.Geometry.Polygraph.ArrangementPointScheme
import QtSelection.Geometry.Polygraph.InitialArrangementQuotient

/-!
# Common sections of the initial quotient

A common section on the initial cut avoids its distinguished original
label. Removing that label lowers the required number of horizontal zeros
by one.
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]
  (m : ℕ) (original : Finset ι) (added : Finset κ)

local notation "o" => (Sum.inl () : Unit ⊕ ι)
local notation "incl" => (Function.Embedding.inr : ι ↪ Unit ⊕ ι)
local notation "largeOriginal" => insert o (original.map incl)
local notation "LargeSection" =>
  CommonArrangementSection m 1 largeOriginal {o} added Finset.univ
local notation "SmallSection" => ArrangementSection ι κ (m - 1) original added

private theorem outsideCut (s : LargeSection) : s.val.2.val.2 = {o} :=
  Finset.eq_of_subset_of_card_le s.val.2.property.1 (by simpa using s.val.2.property.2.2)

private theorem exists_insideAssignment (s : LargeSection) :
    ∃ f : κ → ι, s.val.1.val.1 = Sum.inr ∘ f := by
  have hAvoid (j : κ) : s.val.1.val.1 j ≠ o := by
    intro hj
    have ho : o ∈ s.val.2.val.2 := by rw [outsideCut m original added s]; simp
    apply (Finset.disjoint_left.mp s.val.2.property.2.1) ho
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, (congrFun s.property j).symm.trans hj⟩
  obtain ⟨f, hf⟩ := (mem_insideAssignmentFamily_iff ι κ s.val.1.val.1).mpr hAvoid
  exact ⟨f, hf.symm⟩

private def withoutDistinguished (T : Finset (Unit ⊕ ι)) : Finset ι :=
  T.preimage incl (Function.Embedding.injective incl).injOn

omit [DecidableEq ι] in
@[simp] private theorem mem_withoutDistinguished (T : Finset (Unit ⊕ ι)) (i : ι) :
    i ∈ withoutDistinguished T ↔ Sum.inr i ∈ T :=
  Finset.mem_preimage

private theorem insert_distinguished_map (T : Finset (Unit ⊕ ι)) :
    insert o ((withoutDistinguished T).map incl) = insert o T := by
  ext i
  cases i with
  | inl j => cases j; simp
  | inr j => simp [Finset.mem_map]

/-- Along every common section the smaller section describes exactly the
assignment and the horizontal cut on all other labels. -/
theorem commonInitialSections_exists_smaller (s : LargeSection) :
    ∃ v : SmallSection, s.val.1.val.1 = Sum.inr ∘ v.val.1 ∧
      s.val.1.val.2 ∪ s.val.2.val.2 = insert o (v.val.2.map incl) := by
  obtain ⟨f, hf⟩ := exists_insideAssignment m original added s
  let T := withoutDistinguished s.val.1.val.2
  have hT : T ⊆ original := by
    intro i hi
    have hmem := s.val.1.property.1 ((mem_withoutDistinguished _ _).mp hi)
    simpa [Finset.mem_map] using hmem
  have hdis : Disjoint T (added.image f) := by
    apply Finset.disjoint_left.mpr
    intro i hi hfi
    obtain ⟨j, hj, hfj⟩ := Finset.mem_image.mp hfi
    have he : s.val.1.val.1 j = Sum.inr i := (congrFun hf j).trans (congrArg Sum.inr hfj)
    exact Finset.disjoint_left.mp s.val.1.property.2.1 ((mem_withoutDistinguished _ _).mp hi)
      (Finset.mem_image.mpr ⟨j, hj, he⟩)
  have hcard : m - 1 ≤ T.card := by
    have hb : s.val.1.val.2.card ≤ T.card + 1 := calc
      s.val.1.val.2.card ≤ (insert o s.val.1.val.2).card := Finset.card_le_card (Finset.subset_insert _ _)
      _ = (insert o (T.map incl)).card := congrArg Finset.card (insert_distinguished_map _).symm
      _ = T.card + 1 := by simp [Function.Embedding.inr]
    have hm := s.val.1.property.2.2
    omega
  refine ⟨⟨(f, T), hT, hdis, hcard⟩, hf, ?_⟩
  rw [outsideCut m original added s, Finset.union_singleton]
  exact (insert_distinguished_map _).symm

/-- Every smaller arranged section occurs on the initial cut by adjoining the
distinguished horizontal zero. -/
theorem commonInitialSections_exists_larger (v : SmallSection) :
    ∃ s : LargeSection, s.val.1.val.1 = Sum.inr ∘ v.val.1 ∧
      s.val.1.val.2 ∪ s.val.2.val.2 = insert o (v.val.2.map incl) := by
  let f : κ → Unit ⊕ ι := Sum.inr ∘ v.val.1
  let T := insert o (v.val.2.map incl)
  have hT : T ⊆ largeOriginal :=
    Finset.insert_subset_insert _ (Finset.map_subset_map.mpr v.property.1)
  have hdis₁ : Disjoint T (added.image f) := by
    apply Finset.disjoint_left.mpr
    intro i hi hfi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hfi
    have he : v.val.1 j ∈ v.val.2 := by simpa [T, f, Finset.mem_map] using hi
    exact (Finset.disjoint_left.mp v.property.2.1) he (Finset.mem_image_of_mem _ hj)
  have hdis₂ : Disjoint ({o} : Finset (Unit ⊕ ι)) (Finset.univ.image f) := by
    apply Finset.disjoint_left.mpr
    intro i hi hfi
    obtain ⟨j, _, hfj⟩ := Finset.mem_image.mp hfi
    exact Sum.inr_ne_inl (hfj.trans (Finset.mem_singleton.mp hi))
  have hcard : m ≤ T.card := by
    have hm := v.property.2.2
    have he : T.card = v.val.2.card + 1 := by simp [T, Function.Embedding.inr]
    omega
  let s₁ : ArrangementSection (Unit ⊕ ι) κ m largeOriginal added :=
    ⟨(f, T), hT, hdis₁, hcard⟩
  let s₂ : ArrangementSection (Unit ⊕ ι) κ 1 {o} Finset.univ :=
    ⟨(f, {o}), Finset.Subset.refl _, hdis₂, by simp⟩
  refine ⟨⟨(s₁, s₂), rfl⟩, rfl, ?_⟩
  change T ∪ {o} = T
  simp [T, Finset.union_singleton]

end QtSelection.Geometry.Polygraph
