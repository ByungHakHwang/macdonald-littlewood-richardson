import QtSelection.Geometry.Column.TanisakiBranching

/-!
# The monic divisor forced by row multiplicities

A subset of the labelled coordinates retains at least the row length
minus the number of omitted labels from every row. Hence its coordinate
polynomial has a fixed divisor depending on the subset cardinality.
-/

noncomputable section

namespace QtSelection.Geometry.Column

open Polynomial

theorem rowMultiplicityForcedDivisor_dvd {A ι : Type*} [CommRing A] [Fintype ι]
    {H : ℕ} (a : ι → Fin H) (m : Fin H → ℕ)
    (hm : ∀ j, (Finset.univ.filter (fun i ↦ a i = j)).card = m j)
    (z : Fin H → A) (s : Finset ι) :
    (∏ j : Fin H, (X - C (z j)) ^ (m j - (Fintype.card ι - s.card))) ∣
      ∏ i ∈ s, (X - C (z (a i))) := by
  classical
  have hprod : (∏ i ∈ s, (X - C (z (a i)))) =
      ∏ j : Fin H, (X - C (z j)) ^ (s.filter (fun i ↦ a i = j)).card := by
    rw [← Finset.prod_fiberwise' s a (fun j ↦ X - C (z j))]
    simp only [Finset.prod_const]
  rw [hprod]
  apply Finset.prod_dvd_prod_of_dvd
  intro j _
  apply pow_dvd_pow
  let v := Finset.univ.filter (fun i ↦ a i = j)
  let w := s.filter (fun i ↦ a i = j)
  have hwv : w ⊆ v := Finset.filter_subset_filter _ (Finset.subset_univ _)
  have hdiff : v \ w ⊆ Finset.univ \ s := by
    intro i hi
    obtain ⟨hiv, hiw⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun his ↦
      hiw (Finset.mem_filter.mpr ⟨his, (Finset.mem_filter.mp hiv).2⟩)⟩
  have hle := Finset.card_le_card hdiff
  rw [Finset.card_sdiff_of_subset hwv, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ] at hle
  have hv : v.card = m j := hm j
  have hwcard := Finset.card_le_card hwv
  change m j - (Fintype.card ι - s.card) ≤ w.card
  omega

/-- Count the cells at or beyond column `a` either by their rows or by their columns. -/
theorem sum_rowLen_sub_eq_sum_colLen_tail (μ : YoungDiagram) {H : ℕ}
    (hH : μ.colLen 0 ≤ H) (a : ℕ) :
    (∑ j : Fin H, (μ.rowLen j - a)) =
      ∑ k ∈ Finset.Ico a (μ.rowLen 0), μ.colLen k := by
  have hrows := YoungDiagram.card_filter_cells μ (fun p ↦ a ≤ p.2) hH
  have hcols := YoungDiagram.card_filter_cells μ.transpose (fun p ↦ a ≤ p.1)
    (show μ.transpose.colLen 0 ≤ μ.rowLen 0 by rw [YoungDiagram.colLen_transpose])
  have hs : (μ.transpose.cells.filter (fun p ↦ a ≤ p.1)).card =
      (μ.cells.filter (fun p ↦ a ≤ p.2)).card := by
    change (((μ.cells.map (Equiv.prodComm ℕ ℕ).toEmbedding).filter (fun p ↦ a ≤ p.1)).card) = _
    rw [Finset.filter_map, Finset.card_map]
    rfl
  rw [hs] at hcols
  simp only [YoungDiagram.rowLen_transpose] at hcols
  have hIco : (Finset.range (μ.rowLen 0)).filter (fun j ↦ a ≤ j) = Finset.Ico a (μ.rowLen 0) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ μ.rowLen j - a)]
  calc
    _ = ∑ j ∈ Finset.range H, ((Finset.range (μ.rowLen j)).filter (fun k ↦ a ≤ k)).card := by
      apply Finset.sum_congr rfl
      intro j _
      have hr : (Finset.range (μ.rowLen j)).filter (fun k ↦ a ≤ k) = Finset.Ico a (μ.rowLen j) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
      rw [hr, Nat.card_Ico]
    _ = (μ.cells.filter (fun p ↦ a ≤ p.2)).card := hrows.symm
    _ = _ := by
      rw [← hIco, Finset.sum_filter, hcols]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : a ≤ j <;> simp [hj]

end QtSelection.Geometry.Column
