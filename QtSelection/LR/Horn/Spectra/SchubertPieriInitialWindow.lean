import QtSelection.LR.Horn.Spectra.SchubertPieriInitialCount
import QtSelection.LR.Horn.Spectra.SchubertPieriHardFirstWindow

/-!
# The first initial branch at an omitted row window

Before the omitted window fills the upper tail, the first branch is
the hard shift past that window. Once the window fills that tail, the
first branch has no line and its fibre is empty.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- An unsaturated initial omitted window gives the precise hard tail. -/
theorem pieriTail_inf_initialOmittedWindow_eq_tail
    (a : Fin p → Fin n) (ha : StrictAnti a) (z : Fin p) (hz : z.val = 0)
    (q : ℕ) (hq : q ≤ ((Finset.univ.image a)ᶜ).card) (hFit : q ≤ n-1-(a z).val) :
    let S := (Finset.univ.image a)ᶜ
    let O := pieriOmittedRows S (pieriCoordinateCut S ((a z).val+1)) q hq
    pieriTail ℂ n ((a z).val+1) ⊓ flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ =
      pieriTail ℂ n ((a z).val+q+1) := by
  let S := (Finset.univ.image a)ᶜ
  let O := pieriOmittedRows S (pieriCoordinateCut S ((a z).val+1)) q hq
  have hCard : O.card = q := card_pieriOmittedRows _ _ _ _
  have hO (i : Fin n) : i ∈ O ↔ a z < i ∧ i.val ≤ (a z).val+q := by
    rw [← hCard]
    exact mem_pieriOmittedRows_pivotComplement_iff_of_fit a ha z hz q hq hFit i
  dsimp only
  apply pieriTail_inf_coordinateComplement_eq_tail_of_cut _ (by omega)
  · intro i hi hcut
    exact Finset.mem_union_right _ ((hO i).mpr ⟨show (a z).val < i.val from by omega,by omega⟩)
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      have hzj : z ≤ j := show z.val ≤ j.val from by omega
      have hj : (a j).val ≤ (a z).val := ha.antitone hzj
      omega
    · exact Nat.lt_succ_of_le ((hO i).mp hi).2

/-- The first initial branch is empty when the omitted window exhausts
all coordinates strictly above the original first pivot. -/
theorem isEmpty_initialPieriBranchFiber_of_saturatedWindow
    (L : Fin 4 → Finset (Fin n)) (x : Fin 3 × Fin n × Fin n → ℂ)
    (a : Fin p → Fin n) (ha : StrictAnti a) (z : Fin p) (hz : z.val = 0)
    (q : ℕ) (hq : q ≤ ((Finset.univ.image a)ᶜ).card) (hSat : n-1-(a z).val ≤ q) :
    let S := (Finset.univ.image a)ᶜ
    let O := pieriOmittedRows S (pieriCoordinateCut S ((a z).val+1)) q hq
    IsEmpty (InitialPieriBranchFiber L x a O z) := by
  dsimp only
  refine ⟨fun W ↦ ?_⟩
  have hLine := W.property.2.2.2.2.2.2
  have hZero := pieriTail_inf_omittedPivotWindow_eq_bot_of_sat a ha z hz q hq hSat
  dsimp only at hZero
  rw [inf_assoc,hZero,inf_bot_eq] at hLine
  exact hLine rfl

end QtSelection.LR.Horn
