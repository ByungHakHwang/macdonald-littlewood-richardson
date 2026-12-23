import QtSelection.LR.Horn.Spectra.SchubertCellDeformation

/-!
# The closure of a Schubert cell on full-rank matrix frames

The weak incidence locus is closed on full-rank frames by its maximal
minor equations. Raising pivots gives all the specializations required
for the reverse containment.
-/

noncomputable section

open Set
open scoped Matrix

namespace QtSelection.LR.Horn

theorem card_prefix_image {n r : ℕ} (f : Fin r → Fin n) (hf : Function.Injective f) (a : ℕ) :
    ((Finset.univ.image f) ∩ spectralPrefix n a).card = (Finset.univ.filter fun i ↦ (f i).val < a).card := by
  let e : Fin r ↪ Fin n := ⟨f, hf⟩
  have h : ((Finset.univ.image f) ∩ spectralPrefix n a) =
      (Finset.univ.filter fun i ↦ (f i).val < a).map e := by
    ext k
    rw [Finset.mem_inter, Finset.mem_image, mem_spectralPrefix, Finset.mem_map]
    constructor
    · rintro ⟨⟨i, _, rfl⟩, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, Finset.mem_univ i, rfl⟩, (Finset.mem_filter.mp hi).2⟩
  rw [h, Finset.card_map]

theorem slotwise_le_of_prefix_card_le {n r : ℕ} (s t : Fin r → Fin n)
    (hs : StrictMono s) (ht : StrictMono t)
    (h : ∀ a ≤ n, ((Finset.univ.image t) ∩ spectralPrefix n a).card ≤
      ((Finset.univ.image s) ∩ spectralPrefix n a).card) : ∀ i, s i ≤ t i := by
  intro i
  by_contra! hi
  let a := (t i).val+1
  have ha : a ≤ n := Nat.succ_le_of_lt (t i).isLt
  have hT : (Finset.univ.filter fun j ↦ (t j).val < a) = Finset.Iic i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    change (t j).val < (t i).val+1 ↔ j ≤ i
    rw [Nat.lt_succ_iff]
    exact ht.le_iff_le
  have hS : (Finset.univ.filter fun j ↦ (s j).val < a) ⊆ Finset.Iio i := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    change (s j).val < (t i).val+1 at hj'
    exact Finset.mem_Iio.mpr (hs.lt_iff_lt.mp ((Nat.lt_succ_iff.mp hj').trans_lt hi))
  have hBound := h a ha
  rw [card_prefix_image t ht.injective, card_prefix_image s hs.injective, hT, Fin.card_Iic] at hBound
  have hUpper := Finset.card_le_card hS
  rw [Fin.card_Iio] at hUpper
  omega

theorem image_orderEmbOfFin_univ {n r : ℕ} (S : Finset (Fin n)) (hS : S.card = r) :
    Finset.univ.image (S.orderEmbOfFin hS) = S :=
  Finset.image_orderEmbOfFin_univ S hS

end QtSelection.LR.Horn
