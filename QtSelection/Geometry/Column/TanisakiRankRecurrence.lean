import QtSelection.Geometry.Column.TanisakiFiltration

/-!
# The Garsia–Procesi dimension bound by row deletion

The dimension of the larger Tanisaki quotient is bounded by the sum of
the dimensions for all one-box row deletions, with equal rows counted
separately. This is the upper bound in the Garsia–Procesi induction.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas

variable (K : Type u) [Field K] (μ : YoungDiagram)

local notation "Labels" => OrderedLabel μ.card
local notation "Q" => tanisakiQuotient K μ
local notation "P" => tanisakiPowerSubmodule K μ

private theorem tanisakiPowerSubmodule_succ_le (i : Labels) (j : ℕ) :
    P i (j + 1) ≤ P i j := by
  change tanisakiPowerIdeal K μ i (j + 1) ≤ tanisakiPowerIdeal K μ i j
  unfold tanisakiPowerIdeal
  apply Ideal.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  exact Ideal.mem_span_singleton.mpr ⟨tanisakiCoordinate K μ i, pow_succ _ _⟩

private theorem finrank_tanisakiPowerFiltrationPiece_add_next (i : Labels) (j : ℕ) :
    Module.finrank K (tanisakiPowerFiltrationPiece K μ i j) +
      Module.finrank K (P i (j + 1)) = Module.finrank K (P i j) := by
  have he := (Submodule.comapSubtypeEquivOfLe (tanisakiPowerSubmodule_succ_le K μ i j)).finrank_eq
  change Module.finrank K (tanisakiPowerFiltrationNext K μ i j) =
    Module.finrank K (P i (j + 1)) at he
  rw [← he]
  exact (tanisakiPowerFiltrationNext K μ i j).finrank_quotient_add_finrank

/-- The power filtration computes the dimension of the Tanisaki quotient
as the sum of the dimensions of its successive quotients. -/
theorem finrank_tanisakiQuotient_eq_sum_powerFiltration (i : Labels) :
    Module.finrank K Q =
      ∑ j ∈ Finset.range (μ.colLen 0), Module.finrank K (tanisakiPowerFiltrationPiece K μ i j) := by
  have hsum (r : ℕ) :
      (∑ j ∈ Finset.range r, Module.finrank K (tanisakiPowerFiltrationPiece K μ i j)) +
        Module.finrank K (P i r) = Module.finrank K Q := by
    induction r with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, zero_add]
      have hp : P i 0 = ⊤ := by
        simp only [tanisakiPowerSubmodule, tanisakiPowerIdeal, pow_zero, Ideal.span_singleton_one,
          Submodule.restrictScalars_top]
      rw [hp, finrank_top]
    | succ r ih =>
      rw [Finset.sum_range_succ, Nat.add_assoc, finrank_tanisakiPowerFiltrationPiece_add_next]
      exact ih
  have hbot : P i (μ.colLen 0) = ⊥ := by
    simp only [tanisakiPowerSubmodule, tanisakiPowerIdeal, tanisakiCoordinate_pow_height_eq_zero,
      Ideal.span_singleton_zero, Submodule.restrictScalars_bot]
  have h := hsum (μ.colLen 0)
  rw [hbot, finrank_bot, add_zero] at h
  exact h.symm

/-- The corner at the bottom of the column containing the end of row `j`.
The bottommost row with that length gives the sorted one-box row deletion. -/
def tanisakiRowCorner (j : ℕ) : ℕ × ℕ :=
  (μ.colLen (μ.rowLen j - 1) - 1, μ.rowLen j - 1)

theorem tanisakiRowCorner_rowLen (j : ℕ) (hj : j < μ.colLen 0) :
    μ.rowLen j = (tanisakiRowCorner μ j).2 + 1 := by
  have hcell : (j, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hj
  have hpos : 0 < μ.rowLen j := YoungDiagram.mem_iff_lt_rowLen.mp hcell
  unfold tanisakiRowCorner
  omega

theorem tanisakiRowCorner_isCorner (j : ℕ) (hj : j < μ.colLen 0) :
    μ.IsCorner (tanisakiRowCorner μ j) := by
  let a := μ.rowLen j - 1
  let b := μ.colLen a - 1
  have hrow : μ.rowLen j = a + 1 := tanisakiRowCorner_rowLen μ j hj
  have ha : (j, a) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  have hb : j < μ.colLen a := YoungDiagram.mem_iff_lt_colLen.mp ha
  have hle : j ≤ b := by dsimp only [b]; omega
  change μ.IsCorner (b, a)
  refine ⟨YoungDiagram.mem_iff_lt_colLen.mpr (by dsimp only [b]; omega), ?_, ?_⟩
  · intro h
    have hr : a + 1 < μ.rowLen b := YoungDiagram.mem_iff_lt_rowLen.mp h
    have hd := μ.rowLen_anti j b hle
    omega
  · intro h
    have hr : b + 1 < μ.colLen a := YoungDiagram.mem_iff_lt_colLen.mp h
    dsimp only [b] at hr
    omega

/-- Delete one box in row `j` and sort the row lengths again. -/
def tanisakiRowRemoval (j : ℕ) : YoungDiagram :=
  μ.erase (tanisakiRowCorner μ j)

theorem tanisakiRowRemoval_card_succ (j : ℕ) (hj : j < μ.colLen 0) :
    (tanisakiRowRemoval μ j).card + 1 = μ.card :=
  (tanisakiRowCorner_isCorner μ j hj).card_erase

private theorem exists_erase_label_embedding {c : ℕ × ℕ} (hc : μ.IsCorner c) (i : OrderedLabel.{u} μ.card) :
    ∃ e : OrderedLabel.{u} (μ.erase c).card ↪ OrderedLabel.{u} μ.card, Set.range e = {i}ᶜ := by
  classical
  let T : Finset (OrderedLabel.{u} μ.card) := Finset.univ.erase i
  have hcard : Fintype.card (OrderedLabel.{u} (μ.erase c).card) = Fintype.card (↥T) := by
    simp only [T, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_ulift, Fintype.card_fin]
    have h := hc.card_erase
    omega
  let e := Fintype.equivOfCardEq hcard
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  ext a
  change (∃ b, (e b).val = a) ↔ a ≠ i
  constructor
  · rintro ⟨b, rfl⟩
    exact (Finset.mem_erase.mp (e b).property).1
  · intro ha
    let t : T := ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩⟩
    exact ⟨e.symm t, congrArg Subtype.val (e.apply_symm_apply t)⟩

/-- The dimension bound from the smaller quotients, including one summand
for every row. -/
theorem tanisakiQuotient_finrank_le_sum_rowRemovals (i : OrderedLabel.{u} μ.card) :
    Module.finrank K Q ≤
      ∑ j ∈ Finset.range (μ.colLen 0), Module.finrank K (tanisakiQuotient K (tanisakiRowRemoval μ j)) := by
  rw [finrank_tanisakiQuotient_eq_sum_powerFiltration K μ i]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hc := tanisakiRowCorner_isCorner μ j hj'
  have hrow := tanisakiRowCorner_rowLen μ j hj'
  obtain ⟨e, he⟩ := exists_erase_label_embedding μ hc i
  have hi : i ∉ Set.range e := by rw [he]; simp
  exact LinearMap.finrank_le_finrank_of_surjective
    (tanisakiCornerToPowerFiltrationPiece_surjective K μ hc j hrow i e hi he)

end QtSelection.Geometry.Column
