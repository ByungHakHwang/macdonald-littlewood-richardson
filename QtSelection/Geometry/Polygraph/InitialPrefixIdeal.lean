import QtSelection.Geometry.Polygraph.InitialCommonIdeal
import QtSelection.Geometry.Polygraph.RankTwoArrangementComponents

/-!
# Reduced initial intersections for the ordered prefixes
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open RankTwo (labelPrefix mem_labelPrefix)

variable (n : ℕ)

local notation "o" => (Sum.inl () : Unit ⊕ Fin n)
local notation "incl" => (Function.Embedding.inr : Fin n ↪ Unit ⊕ Fin n)
/-- The distinguished label followed by a prefix of the remaining labels. -/
def initialOriginalPrefix (r : ℕ) : Finset (Unit ⊕ Fin n) :=
  insert o ((labelPrefix n (r - 1)).map incl)

/-- Identify the distinguished original label with zero and number all
other labels in the induced order. -/
def initialOriginalEquiv : (Unit ⊕ Fin n) ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases o Sum.inr
  left_inv := by
    rintro (u | i)
    · cases u
      exact Fin.cases_zero
    · exact Fin.cases_succ i
  right_inv := by
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · simp

@[simp]
theorem initialOriginalEquiv_distinguished : initialOriginalEquiv n o = 0 := rfl

@[simp]
theorem initialOriginalEquiv_inr (i : Fin n) : initialOriginalEquiv n (Sum.inr i) = i.succ := rfl

theorem mem_initialOriginalPrefix_iff (r : ℕ) (hr : 0 < r) (i : Unit ⊕ Fin n) :
    i ∈ initialOriginalPrefix n r ↔ (initialOriginalEquiv n i).val < r := by
  unfold initialOriginalPrefix
  rcases i with u | j
  · cases u
    simp [hr]
  · simp [Finset.mem_map]
    omega

theorem map_initialOriginalPrefix (r : ℕ) (hr : 0 < r) :
    (initialOriginalPrefix n r).map (initialOriginalEquiv n).toEmbedding = labelPrefix (n + 1) r := by
  ext i
  obtain ⟨j, rfl⟩ := (initialOriginalEquiv n).surjective i
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_labelPrefix,
    mem_initialOriginalPrefix_iff n r hr]

variable (K : Type*) [Field K] (κ : Type*) [Fintype κ]

/-- For every nonempty original prefix, the arrangement in the first
quotient is the reduced intersection specified by the common-basis induction. -/
theorem radical_sup_initialArrangementIdeal_eq_commonPrefix (m r : ℕ) (hr : 0 < r)
    (added : Finset κ) :
    ((arrangementIdeal K (Unit ⊕ Fin n) κ m (initialOriginalPrefix n r) added) ⊔
      initialArrangementIdeal K (Fin n) κ).radical =
      commonArrangementIdeal m 1 (initialOriginalPrefix n r) {o} added Finset.univ K := by
  let order : LinearOrder (Unit ⊕ Fin n) := (initialOriginalEquiv n).linearOrder
  have hdown (r : ℕ) (hr : 0 < r) : ∀ ⦃i j : Unit ⊕ Fin n⦄,
      order.toLE.le i j → j ∈ initialOriginalPrefix n r → i ∈ initialOriginalPrefix n r := by
    intro i j hij hj
    have hij' : (initialOriginalEquiv n i).val ≤ (initialOriginalEquiv n j).val := hij
    exact (mem_initialOriginalPrefix_iff n r hr i).mpr
      (lt_of_le_of_lt hij' ((mem_initialOriginalPrefix_iff n r hr j).mp hj))
  have hsingle : initialOriginalPrefix n 1 = {o} := by
    have hEmpty : labelPrefix n 0 = ∅ := by ext; simp
    simp [initialOriginalPrefix, hEmpty]
  have hz : ∀ ⦃i j : Unit ⊕ Fin n⦄, order.toLE.le i j →
      j ∈ ({o} : Finset _) → i ∈ ({o} : Finset _) :=
    hsingle ▸ hdown 1 (by decide)
  rw [initialArrangementIdeal,
    @radical_sup_arrangementIdeal_eq_commonArrangementIdeal K (Unit ⊕ Fin n) κ
      _ _ _ order m 1 (initialOriginalPrefix n r) {o} added Finset.univ (hdown r hr) hz]

end QtSelection.Geometry.Polygraph
