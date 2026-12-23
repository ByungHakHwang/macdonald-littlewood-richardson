import QtSelection.LR.Horn.Spectra.SchubertPieriAdjacentLabels
import QtSelection.LR.Horn.Spectra.SchubertPieriChildRegularity

/-!
# Pivot displacement and the relative frame dimension

Each unit increase in a tail word lowers its head Schubert cell
dimension by one. The full frame chart loses at least this many
variables when the other positions can only move into boundaries.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- Reversed slots lose exactly the total displacement of the tail word. -/
theorem card_pi_pieriWordHeadPositions_add_displacement
    (b c : Fin p → Fin n) (hb : StrictAnti b) (hc : StrictAnti c) (hLe : ∀ i, b i ≤ c i) :
    (pi (pieriWordHeadPositions c)).card + ∑ j, ((c j).val-(b j).val) =
      (pi (pieriWordHeadPositions b)).card := by
  let hB := card_pieriWordHeadPositions b hb
  let hC := card_pieriWordHeadPositions c hc
  have hBsum := sum_positions_eq_card_pi_add (pieriWordHeadPositions b) hB
  have hCsum := sum_positions_eq_card_pi_add (pieriWordHeadPositions c) hC
  rw [orderEmbOfFin_pieriWordHeadPositions b hb hB] at hBsum
  rw [orderEmbOfFin_pieriWordHeadPositions c hc hC] at hCsum
  change (∑ j, (b j).rev.val) = _ at hBsum
  change (∑ j, (c j).rev.val) = _ at hCsum
  have hSum : (∑ j, (c j).rev.val) + (∑ j, ((c j).val-(b j).val)) = ∑ j, (b j).rev.val := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hJ : (b j).val ≤ (c j).val := hLe j
    simp only [Fin.val_rev]
    omega
  omega

/-- A boundary in several flags loses at least the displacement in
the distinguished middle flag. -/
theorem card_schubertFrameVariable_add_middle_displacement_le
    (S₀ S : Finset (Fin n)) (T T' : Fin 3 → Finset (Fin n))
    (hS₀ : S₀.card = p) (hS : S.card = p)
    (hT : ∀ j, (T j).card = p) (hT' : ∀ j, (T' j).card = p)
    (hRef : (pi S₀).card ≤ (pi S).card)
    (h₀ : (pi (T' 0)).card ≤ (pi (T 0)).card)
    (h₂ : (pi (T' 2)).card ≤ (pi (T 2)).card)
    {d : ℕ} (h₁ : (pi (T' 1)).card+d = (pi (T 1)).card) :
    Fintype.card (SchubertFrameVariable S₀ T') + d ≤ Fintype.card (SchubertFrameVariable S T) := by
  simp only [card_schubertFrameVariable,hS₀,hS,Finset.card_compl,Fintype.card_fin,hT,hT',Fin.sum_univ_three]
  omega

end QtSelection.LR.Horn
