import QtSelection.LR.Horn.Spectra.SchubertPieriActiveCut
import QtSelection.LR.Horn.Spectra.SchubertPieriStageFiberPartition

/-!
# Empty branches at an inactive saturated cut

If the changed pivot is omitted, all surviving coordinates of the
parent precede it. Every successor moves a pivot forward, so its
retained relative section is empty as well.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ

/-- A relative fibre is empty whenever all support rows precede its
changed pivot. -/
theorem isEmpty_schubertPieriRelativeFiber_of_support_precedes (L : Fin 3 → Finset (Fin n))
    (a b : Fin p → Fin n) (j : Fin p) (O : Finset (Fin n)) (y : Frames n)
    (hRows : ∀ r ∈ ((Finset.univ.image a) ∪ O)ᶜ, r < b j) :
    IsEmpty (schubertPieriRelativeFiber L a b j O y) := by
  refine ⟨fun w ↦ ?_⟩
  have hMeet := w.property.2
  have hZero := flagCoordinateSubspace_inf_pieriTail_eq_bot ((Finset.univ.image a ∪ O)ᶜ) (b j).val
    (fun r hr ↦ hRows r hr)
  rw [inf_assoc,inf_comm _ (flagCoordinateSubspace _),hZero,inf_bot_eq] at hMeet
  exact hMeet rfl

/-- An inactive canonical cut has zero relative counts for its parent
and for all one-position successors. -/
theorem isEmpty_relativePieriLayer_of_inactiveCut
    (L : Fin 3 → Finset (Fin n)) (a b : Fin p → Fin n)
    (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b))
    (j : Fin p) (O O' : Finset (Fin n)) (y : Frames n)
    (hSub : ((Finset.univ.image a) ∪ O)ᶜ ⊆ ((Finset.univ.image a) ∪ O')ᶜ)
    (hOmit : b j ∉ ((Finset.univ.image a) ∪ O)ᶜ)
    (hRows : ∀ r ∈ ((Finset.univ.image a) ∪ O')ᶜ, r ≤ b j) :
    IsEmpty (schubertPieriRelativeFiber L a b j O y) ∧
      ∀ s : PieriStageSuccessor a b j,
        IsEmpty (schubertPieriRelativeFiber (pieriStageChildPositions L s.val.1) a s.val.1 s.val.2 O' y) := by
  refine ⟨isEmpty_schubertPieriRelativeFiber_of_support_precedes L a b j O y
    (fun r hr ↦ lt_of_le_of_ne (hRows r (hSub hr)) (fun he ↦ hOmit (he ▸ hr))),?_⟩
  intro s
  apply isEmpty_schubertPieriRelativeFiber_of_support_precedes
  intro r hr
  have hParent : (b j).val ≤ (b s.val.2).val := hInter.strictAnti.antitone s.property.1
  have hChild : (s.val.1 s.val.2).val = (b s.val.2).val+1 := by
    simpa only [Function.comp_apply,pieriIncrement,ite_true] using congrFun s.property.2.1 s.val.2
  have hR : r.val ≤ (b j).val := hRows r hr
  change r.val < (s.val.1 s.val.2).val
  omega

end QtSelection.LR.Horn
