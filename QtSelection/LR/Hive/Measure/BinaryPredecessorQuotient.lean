import Mathlib.Data.Fintype.EquivFin
import QtSelection.LR.Hive.Measure.BinaryPredecessorRecursion

/-!
# Realizations after identifying reversible transfer chains

Copy equations identify mutually reachable edges. Binary predecessor
recursion on the quotient then produces a realization on the original
edges with the prescribed descendant support.
-/

namespace QtSelection.LR.Hive.Measure

/-- Both directions of reachability along transfers. -/
def MutuallyReachable {ι : Type*} (step : ι → ι → Prop) (i j : ι) : Prop :=
  Relation.ReflTransGen step i j ∧ Relation.ReflTransGen step j i

/-- Equal-rank transfers copy their values. Strict transfers add the
values of two inputs, with the pair unique up to order and reversible
transfer chains. Every root admits a nonnegative realization supported
precisely on its descendants. -/
theorem exists_binaryPredecessor_quotient_realization {ι : Type*} [Finite ι]
    (rank : ι → ℝ) (step : ι → ι → Prop) (adds : ι → ι → ι → Prop) (root : ι)
    (hMonotone : ∀ {a c}, step a c → rank a ≤ rank c)
    (hReverse : ∀ {a c}, step a c → rank a = rank c → step c a)
    (hStrictAdd : ∀ {a c}, step a c → rank a < rank c → BinaryPredecessor adds a c)
    (hAddLower : ∀ {a b c}, adds a b c → rank a < rank c ∧ rank b < rank c)
    (hAddStep : ∀ {a b c}, adds a b c → step a c ∧ step b c)
    (hUnique : ∀ {a b c a' b' c'}, adds a b c → adds a' b' c' → MutuallyReachable step c c' →
      (MutuallyReachable step a a' ∧ MutuallyReachable step b b') ∨
      (MutuallyReachable step a b' ∧ MutuallyReachable step b a'))
    (hRoot : ∀ {a}, Relation.ReflTransGen step a root → Relation.ReflTransGen step root a) :
    ∃ v : ι → ℝ, (∀ c, 0 ≤ v c) ∧ v root = 1 ∧
      (∀ {a c}, step a c → rank a = rank c → v a = v c) ∧
      (∀ {a b c}, adds a b c → v c = v a + v b) ∧
      ∀ c, 0 < v c ↔ Relation.ReflTransGen step root c := by
  have rank_le {a c : ι} (h : Relation.ReflTransGen step a c) : rank a ≤ rank c := by
    induction h with
    | refl => exact le_rfl
    | tail _ hStep ih => exact ih.trans (hMonotone hStep)
  let equiv : Setoid ι :=
    ⟨MutuallyReachable step, fun _ ↦ ⟨.refl, .refl⟩,
      fun h ↦ ⟨h.2, h.1⟩, fun h h' ↦ ⟨h.1.trans h'.1, h'.2.trans h.2⟩⟩
  let classOf := Quotient.mk equiv
  let classRank : Quotient equiv → ℝ := Quotient.lift rank fun _ _ h ↦
    (rank_le h.1).antisymm (rank_le h.2)
  let classAdds (A B C : Quotient equiv) := ∃ a b c, adds a b c ∧
    classOf a = A ∧ classOf b = B ∧ classOf c = C
  have class_eq {a b : ι} : classOf a = classOf b ↔ MutuallyReachable step a b :=
    ⟨Quotient.exact, @Quotient.sound ι equiv a b⟩
  have class_rank {A B C : Quotient equiv} (h : classAdds A B C) :
      classRank A < classRank C ∧ classRank B < classRank C := by
    obtain ⟨a, b, c, h, rfl, rfl, rfl⟩ := h
    exact hAddLower h
  have class_unique {A B A' B' C : Quotient equiv} (h : classAdds A B C)
      (h' : classAdds A' B' C) : (A = A' ∧ B = B') ∨ (A = B' ∧ B = A') := by
    obtain ⟨a, b, c, h, rfl, rfl, rfl⟩ := h
    obtain ⟨a', b', c', h', rfl, rfl, hc⟩ := h'
    obtain ⟨ha, hb⟩ | ⟨ha, hb⟩ := hUnique h h' (class_eq.mp hc.symm)
    · exact Or.inl ⟨class_eq.mpr ha, class_eq.mpr hb⟩
    · exact Or.inr ⟨class_eq.mpr ha, class_eq.mpr hb⟩
  have class_root : ¬ ∃ A B, classAdds A B (classOf root) := by
    rintro ⟨A, B, a, b, c, h, _, _, hc⟩
    have hToRoot := (class_eq.mp hc).1
    have hTo := (Relation.ReflTransGen.single (hAddStep h).1).trans hToRoot
    exact (hAddLower h).1.not_ge (rank_le (hToRoot.trans (hRoot hTo)))
  obtain ⟨value, nonneg, at_root, add, positive⟩ := exists_binaryPredecessor_realization
    classRank classAdds (classOf root) class_rank class_unique class_root
  have class_reached {a c : ι} (h : Relation.ReflTransGen step a c) :
      Relation.ReflTransGen (BinaryPredecessor classAdds) (classOf a) (classOf c) := by
    induction h with
    | refl => exact .refl
    | @tail b c _ hStep ih =>
      obtain hlt | heq := lt_or_eq_of_le (hMonotone hStep)
      · obtain ⟨d, hAdd | hAdd⟩ := hStrictAdd hStep hlt
        · exact ih.tail ⟨classOf d, Or.inl ⟨b, d, c, hAdd, rfl, rfl, rfl⟩⟩
        · exact ih.tail ⟨classOf d, Or.inr ⟨d, b, c, hAdd, rfl, rfl, rfl⟩⟩
      · exact (class_eq.mpr ⟨.single hStep, .single (hReverse hStep heq)⟩) ▸ ih
  have step_of_class {A C : Quotient equiv} (h : BinaryPredecessor classAdds A C) :
      ∃ a c, step a c ∧ classOf a = A ∧ classOf c = C := by
    obtain ⟨B, h | h⟩ := h
    · obtain ⟨a, b, c, h, ha, _, hc⟩ := h
      exact ⟨a, c, (hAddStep h).1, ha, hc⟩
    · obtain ⟨b, a, c, h, _, ha, hc⟩ := h
      exact ⟨a, c, (hAddStep h).2, ha, hc⟩
  have reached_of_class {C : Quotient equiv}
      (h : Relation.ReflTransGen (BinaryPredecessor classAdds) (classOf root) C) :
      ∀ c, classOf c = C → Relation.ReflTransGen step root c := by
    induction h with
    | refl => exact fun _ hc ↦ (class_eq.mp hc).2
    | tail _ hStep ih =>
      intro c hc
      obtain ⟨a, b, hab, ha, hb⟩ := step_of_class hStep
      exact ((ih a ha).tail hab).trans (class_eq.mp (hb.trans hc.symm)).1
  refine ⟨value ∘ classOf, fun c ↦ nonneg (classOf c), at_root, ?_, ?_, ?_⟩
  · intro a c h heq
    exact congrArg value (class_eq.mpr ⟨.single h, .single (hReverse h heq)⟩)
  · intro a b c h
    exact add ⟨a, b, c, h, rfl, rfl, rfl⟩
  · intro c
    exact (positive (classOf c)).trans ⟨fun h ↦ reached_of_class h c rfl, class_reached⟩

end QtSelection.LR.Hive.Measure
