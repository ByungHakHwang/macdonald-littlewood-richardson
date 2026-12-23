import QtSelection.LR.Hive.Measure.RigidPathOccurrence

/-!
# Injections from neighboring path occurrences

Assign each obtuse corner occurrence to an adjacent acute corner
occurrence. A collision at an acute occurrence would consist of its
preceding and following occurrences.
-/

namespace QtSelection.LR.Hive.Measure

/-- Two positions in a finite path are adjacent if one immediately
follows the other. -/
def ConsecutiveOccurrences {m : ℕ} (i j : Fin m) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- Choosing an adjacent target for every source gives an injection if
there is no target flanked by two sources. -/
theorem nonempty_embedding_of_consecutiveOccurrences {m : ℕ} (source target : Fin m → Prop)
    (hNeighbor : ∀ i, source i → ∃ j, ConsecutiveOccurrences i j ∧ target j)
    (hNoCollision : ∀ {i j k : Fin m}, i.val + 1 = j.val → j.val + 1 = k.val →
      source i → target j → source k → False) :
    Nonempty ({i : Fin m // source i} ↪ {j : Fin m // target j}) := by
  classical
  let f (i : {i : Fin m // source i}) : {j : Fin m // target j} :=
    ⟨Classical.choose (hNeighbor i.val i.property), (Classical.choose_spec (hNeighbor i.val i.property)).2⟩
  have related (i : {i : Fin m // source i}) : ConsecutiveOccurrences i.val (f i).val :=
    (Classical.choose_spec (hNeighbor i.val i.property)).1
  refine ⟨⟨f, ?_⟩⟩
  intro i k h
  have hEqual : (f i).val = (f k).val := congrArg Subtype.val h
  have hi := related i
  have hk := related k
  rw [← hEqual] at hk
  apply Subtype.ext
  apply Fin.ext
  rcases hi with hi | hi <;> rcases hk with hk | hk
  · omega
  · exact (hNoCollision hi hk i.property (f i).property k.property).elim
  · exact (hNoCollision hk hi k.property (f i).property i.property).elim
  · omega

end QtSelection.LR.Hive.Measure
