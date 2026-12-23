import QtSelection.LR.Horn.Spectra.SchubertPieriHardPersistence
import QtSelection.LR.Horn.Spectra.SchubertPieriCountReindex

/-!
# Count conservation along the hard first branch

A hard branch has the count of its completed terminal label. Advancing
the unique first pivot preserves that label and preserves overflow.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p t d : ℕ}

/-- The terminal-label count for a branch whose first changed pivot
has index zero, with zero when its completion exceeds the range. -/
def hardFirstPieriCount (a : Fin p → Fin n) (b : BoundedPieriWord (Fin.val ∘ a) n t)
    (z : Fin p) (hz : z.val = 0) (ht : t ≤ d)
    (terminal : BoundedPieriWord (Fin.val ∘ a) n d → ℕ) : ℕ :=
  if h : (b.val z).val+(d-t) < n then terminal (completeFirstPieriWord a b z hz ht h) else 0

@[simp] theorem hardFirstPieriCount_terminal (a : Fin p → Fin n) (b : BoundedPieriWord (Fin.val ∘ a) n d)
    (z : Fin p) (hz : z.val = 0) (f : BoundedPieriWord (Fin.val ∘ a) n d → ℕ) :
    hardFirstPieriCount a b z hz le_rfl f = f b := by
  have h : (b.val z).val+(d-d) < n := by simp
  rw [hardFirstPieriCount, dite_eq_left h, completeFirstPieriWord_terminal]

/-- The hard count satisfies the exact bounded-word recurrence,
including the case where the first pivot has no successor. -/
theorem hardFirstPieriCount_step (a : Fin p → Fin n) (b : BoundedPieriWord (Fin.val ∘ a) n t)
    (z : Fin p) (hz : z.val = 0) (hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b.val) z)
    (ht : t < d) [Fintype (BoundedPieriNextIndex (Fin.val ∘ a) b)]
    (f : BoundedPieriWord (Fin.val ∘ a) n d → ℕ) :
    hardFirstPieriCount a b z hz ht.le f =
      ∑ i : BoundedPieriNextIndex (Fin.val ∘ a) b,
        hardFirstPieriCount a (boundedPieriNextWord (Fin.val ∘ a) b i) z hz (Nat.succ_le_of_lt ht) f := by
  classical
  let e := pieriStageSuccessorEquivBoundedNextIndex a b z hFirst
  by_cases hBound : (b.val z).val+1 < n
  · let S := PieriStageSuccessor a b.val z
    let _ : Fintype S := Fintype.ofFinite _
    let v := firstPieriStageSuccessor a b.val z hz b.property.1 hBound
    let c := boundedPieriNextWord (Fin.val ∘ a) b (e v)
    let g (s : S) := hardFirstPieriCount a (boundedPieriNextWord (Fin.val ∘ a) b (e s)) z hz (Nat.succ_le_of_lt ht) f
    have hInc : Fin.val ∘ c.val = pieriIncrement (Fin.val ∘ b.val) z := by
      change Fin.val ∘ (boundedPieriNextWord (Fin.val ∘ a) b
        (pieriStageSuccessorEquivBoundedNextIndex a b z hFirst v)).val = _
      rw [pieriStageSuccessorEquivBoundedNextIndex_word]
      exact v.property.2.1
    have hCut : (c.val z).val+(d-(t+1)) = (b.val z).val+(d-t) := by
      have h := firstPieriEffectiveCut_succ_eq b.val c.val z (d-t) (Nat.sub_pos_of_lt ht) hInc
      rw [Nat.sub_sub] at h
      exact h
    have hSame : hardFirstPieriCount a b z hz ht.le f = hardFirstPieriCount a c z hz (Nat.succ_le_of_lt ht) f := by
      unfold hardFirstPieriCount
      by_cases hFit : (b.val z).val+(d-t) < n
      · have hFit' : (c.val z).val+(d-(t+1)) < n := by rwa [hCut]
        rw [dite_eq_left hFit,dite_eq_left hFit']
        exact congrArg f (completeFirstPieriWord_succ_eq a b c z hz ht hInc hFit hFit')
      · have hFit' : ¬ (c.val z).val+(d-(t+1)) < n := by rwa [hCut]
        rw [dite_eq_right hFit,dite_eq_right hFit']
    calc
      _ = g v := hSame
      _ = ∑ s : S, g s := (sum_pieriStageSuccessor_first a b.val z hz b.property.1 hBound g).symm
      _ = _ := Fintype.sum_equiv e _ _ (fun s ↦ rfl)
  · let hEmpty := isEmpty_pieriStageSuccessor_first_of_bound_le a b.val z hz (Nat.le_of_not_gt hBound)
    let _ : IsEmpty (BoundedPieriNextIndex (Fin.val ∘ a) b) := ⟨fun i ↦ hEmpty.false (e.symm i)⟩
    have hFit : ¬ (b.val z).val+(d-t) < n := by omega
    rw [hardFirstPieriCount, dite_eq_right hFit, Finset.univ_eq_empty, Finset.sum_empty]

end QtSelection.LR.Horn
