module

public import PartitionDivision.Division.Factorization
public import PartitionDivision.Macdonald.SchurPrincipal
public import QtSelection.Hook
public import QtSelection.Diagram
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp

/-!
# The vertical Pieri row-pair coefficient in cell form

For each old cell in an unchanged row, contributing pairs are indexed by
the consecutive new row indices in its column. Their hook ratios telescope.
-/

@[expose] public section

namespace QtSelection.Macdonald

open Nat.PartitionVector.Pieri
open PartitionDivision (addStrip addStrip_apply_of_legal pieriCoefficient)
open PartitionDivision.Macdonald (colLen_zero_youngDiagram_le rowLen_youngDiagram youngDiagram)

noncomputable section

/-- The old cells in a column meeting the added strip, with the changed rows omitted. -/
def verticalPieriCells (before after : YoungDiagram) : Finset (ℕ × ℕ) :=
  before.cells.filter fun c ↦ before.rowLen c.1 = after.rowLen c.1 ∧
    before.colLen c.2 < after.colLen c.2

variable {N : ℕ} {lam : Nat.PartitionVector N} {δ : Strip N}

local notation "D" => youngDiagram lam
local notation "E" => youngDiagram (addStrip lam δ)

private theorem colLen_youngDiagram_le (p : Nat.PartitionVector N) (col : ℕ) :
    (youngDiagram p).colLen col ≤ N :=
  ((youngDiagram p).colLen_anti _ _ (Nat.zero_le col)).trans (colLen_zero_youngDiagram_le p)

private theorem rowLen_after (hδ : IsLegal lam δ) (i : Fin N) :
    (E).rowLen i = lam i + (δ i : ℕ) := by rw [rowLen_youngDiagram, addStrip_apply_of_legal hδ]

private theorem fin_val_eq_one_iff (d : Fin 2) : (d : ℕ) = 1 ↔ d = 1 := by
  change (d : ℕ) = ((1 : Fin 2) : ℕ) ↔ _
  exact Fin.val_injective.eq_iff

private theorem newColumnInterval (hδ : IsLegal lam δ) (j : Fin N) (c : ℕ) :
    (D).colLen c ≤ (j : ℕ) ∧ (j : ℕ) < (E).colLen c ↔ lam j = c ∧ δ j = 1 := by
  have hb := YoungDiagram.mem_iff_lt_rowLen (μ := D) (i := (j : ℕ)) (j := c)
    |>.symm.trans (YoungDiagram.mem_iff_lt_colLen (μ := D))
  have ha := YoungDiagram.mem_iff_lt_rowLen (μ := E) (i := (j : ℕ)) (j := c)
    |>.symm.trans (YoungDiagram.mem_iff_lt_colLen (μ := E))
  rw [rowLen_youngDiagram] at hb
  rw [rowLen_after hδ] at ha
  rw [← not_lt, ← hb, ← ha, not_lt, ← fin_val_eq_one_iff]
  have := (δ j).isLt
  omega

private theorem fiber_mapsTo (hδ : IsLegal lam δ) {ij : Fin N × Fin N}
    (hij : ij ∈ rowPairs δ) : ((ij.1 : ℕ), lam ij.2) ∈ verticalPieriCells D E := by
  have hp := mem_rowPairs.mp hij
  have hdiff : lam ij.2 < lam ij.1 := Nat.sub_pos_iff_lt.mp (rowDifference_pos hδ hij)
  have hOld : ((ij.1 : ℕ), lam ij.2) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr (by
    rw [rowLen_youngDiagram]
    exact hdiff)
  have hNew := (newColumnInterval hδ ij.2 (lam ij.2)).mpr ⟨rfl, hp.2.2⟩
  refine Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr hOld, ?_, ?_⟩
  · rw [rowLen_youngDiagram, rowLen_after hδ, hp.2.1, Fin.val_zero, add_zero]
  · exact lt_of_le_of_lt hNew.1 hNew.2

private theorem pair_factor_eq_hookRatio (hδ : IsLegal lam δ) {ij : Fin N × Fin N}
    (hij : ij ∈ rowPairs δ) :
    pairNum lam qParameter tParameter ij / pairDen lam qParameter tParameter ij =
      hookRatio (rowDifference lam ij - 1, rowDistance ij) /
        hookRatio (rowDifference lam ij - 1, rowDistance ij - 1) := by
  have ha : rowDifference lam ij - 1 + 1 = rowDifference lam ij := by
    have := rowDifference_pos hδ hij
    omega
  have hl : rowDistance ij - 1 + 1 = rowDistance ij := by
    have := rowDistance_pos hij
    omega
  simp only [pairNum, pairDen, binomial, hookRatio, hookLower_eq, hookUpper_eq, ha, hl]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ac_rfl

private theorem telescope_hookRatio (a i low high : ℕ) (hle : low ≤ high) (hi : i + 1 ≤ low) :
    (∏ j ∈ Finset.Ico low high, hookRatio (a, j - i) / hookRatio (a, j - i - 1)) =
      hookRatio (a, high - (i + 1)) / hookRatio (a, low - (i + 1)) := by
  induction high, hle using Nat.le_induction with
  | base => simp [hookRatio_ne_zero]
  | succ high hle ih =>
    rw [Finset.prod_Ico_succ_top hle, ih]
    have h₁ : high - i - 1 = high - (i + 1) := by omega
    have h₂ : high + 1 - (i + 1) = high - i := by omega
    rw [h₁, h₂]
    field_simp [hookRatio_ne_zero]

private theorem fiber_product (hδ : IsLegal lam δ) {c : ℕ × ℕ}
    (hc : c ∈ verticalPieriCells D E) :
    (∏ ij ∈ rowPairs δ with ((ij.1 : ℕ), lam ij.2) = c,
      pairNum lam qParameter tParameter ij / pairDen lam qParameter tParameter ij) =
        hookRatio (hook E c) / hookRatio (hook D c) := by
  rcases c with ⟨r, c⟩
  obtain ⟨hcD, hunchanged, hchanged⟩ := Finset.mem_filter.mp hc
  have hCell : (r, c) ∈ D := (YoungDiagram.mem_cells _).mp hcD
  have hrCol := YoungDiagram.mem_iff_lt_colLen.mp hCell
  let i : Fin N := ⟨r, hrCol.trans_le (colLen_youngDiagram_le lam c)⟩
  have hzero : δ i = 0 := by
    have hv : lam i = lam i + (δ i : ℕ) := by
      change (D).rowLen (i : ℕ) = (E).rowLen (i : ℕ) at hunchanged
      simpa only [rowLen_youngDiagram, rowLen_after hδ] using hunchanged
    apply Fin.val_injective
    change (δ i : ℕ) = 0
    omega
  let j (k : ℕ) (hk : k ∈ Finset.Ico ((D).colLen c) ((E).colLen c)) : Fin N :=
    ⟨k, (Finset.mem_Ico.mp hk).2.trans_le (colLen_youngDiagram_le (addStrip lam δ) c)⟩
  have hj (k : ℕ) (hk : k ∈ Finset.Ico ((D).colLen c) ((E).colLen c)) :
      lam (j k hk) = c ∧ δ (j k hk) = 1 :=
    (newColumnInterval hδ (j k hk) c).mp (Finset.mem_Ico.mp hk)
  have hprod :
      (∏ k ∈ Finset.Ico ((D).colLen c) ((E).colLen c),
        hookRatio (arm D (r, c), k - r) / hookRatio (arm D (r, c), k - r - 1)) =
      ∏ ij ∈ rowPairs δ with ((ij.1 : ℕ), lam ij.2) = (r, c),
        pairNum lam qParameter tParameter ij / pairDen lam qParameter tParameter ij := by
    apply Finset.prod_bij (fun k hk ↦ (i, j k hk))
    · intro k hk
      have hik : i < j k hk := hrCol.trans_le (Finset.mem_Ico.mp hk).1
      exact Finset.mem_filter.mpr ⟨mem_rowPairs.mpr ⟨hik, hzero, (hj k hk).2⟩,
        Prod.ext rfl (hj k hk).1⟩
    · intro k _ k' _ h
      exact congrArg (fun ij : Fin N × Fin N ↦ (ij.2 : ℕ)) h
    · rintro ⟨i', j'⟩ hij
      obtain ⟨hPair, hEq⟩ := Finset.mem_filter.mp hij
      have hRow : i = i' := Fin.val_injective (congrArg Prod.fst hEq).symm
      have hCol : lam j' = c := congrArg Prod.snd hEq
      have hk : (j' : ℕ) ∈ Finset.Ico ((D).colLen c) ((E).colLen c) :=
        Finset.mem_Ico.mpr ((newColumnInterval hδ j' c).mpr ⟨hCol, (mem_rowPairs.mp hPair).2.2⟩)
      exact ⟨j', hk, Prod.ext hRow (Fin.val_injective rfl)⟩
    · intro k hk
      have hik : i < j k hk := hrCol.trans_le (Finset.mem_Ico.mp hk).1
      rw [pair_factor_eq_hookRatio hδ (mem_rowPairs.mpr ⟨hik, hzero, (hj k hk).2⟩)]
      have harm : rowDifference lam (i, j k hk) - 1 = arm D (r, c) := by
        rw [arm, rowDifference]
        change lam i - lam (j k hk) - 1 = (D).rowLen (i : ℕ) - (c + 1)
        rw [(hj k hk).1, rowLen_youngDiagram]
        omega
      rw [harm]
      rfl
  rw [← hprod, telescope_hookRatio _ _ _ _ hchanged.le (Nat.succ_le_of_lt hrCol)]
  have harm : arm E (r, c) = arm D (r, c) := by simp only [arm, ← hunchanged]
  simp only [hook, leg, harm]

/-- Macdonald's vertical Pieri coefficient, written as the product over the
columns of the added strip with its rows omitted. -/
theorem verticalPieriCoefficient_eq_cellProduct (hδ : IsLegal lam δ) :
    pieriCoefficient qParameter tParameter lam δ =
      ∏ c ∈ verticalPieriCells D E, hookRatio (hook E c) / hookRatio (hook D c) := by
  rw [pieriCoefficient, pieriNum, pieriDen, ← Finset.prod_div_distrib,
    ← Finset.prod_fiberwise_of_maps_to (fun _ h ↦ fiber_mapsTo hδ h)]
  exact Finset.prod_congr rfl fun _ hc ↦ fiber_product hδ hc

end
end QtSelection.Macdonald
