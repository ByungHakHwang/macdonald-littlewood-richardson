import QtSelection.LR.Pieri
import QtSelection.LR.Horn.IndexSets.Elementary
import QtSelection.Macdonald.Duality.LRConjugation
import PartitionDivision.TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri

/-!
# Vertical Pieri coefficients in Grassmannian coordinates

An elementary Schur factor is a column. The vertical-strip condition for a
Pieri coefficient says that each selected Grassmannian position stays fixed
or increases by one, with the size of the strip counting the increases.
-/

open MvPolynomial TauCeti YoungDiagram

namespace QtSelection.LR

/-- The Littlewood–Richardson coefficient for a column is the indicator of
a vertical strip of the prescribed size. -/
theorem coefficient_column_eq_ite (d : ℕ) (μ ν : YoungDiagram) :
    open scoped Classical in
    coefficient μ (rowShape d).transpose ν =
      if ν.IsVerticalStrip μ ∧ ν.card = μ.card + d then 1 else 0 := by
  classical
  rw [← coefficient_transpose, YoungDiagram.transpose_transpose, coefficient_rowShape_eq_ite,
    horizontalStrip_iff_interlacedBy, ← YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose,
    YoungDiagram.card_transpose, YoungDiagram.card_transpose]

private theorem eq_column_of_isVerticalStrip_bot {μ : YoungDiagram}
    (h : μ.IsVerticalStrip ⊥) : μ = (rowShape μ.card).transpose := by
  have hHeight : μ.transpose.colLen 0 ≤ 1 := by
    rw [colLen_transpose]
    simpa [rowLen_eq_card, row] using h.rowLen_le_succ 0
  have hCard : μ.transpose.rowLen 0 = μ.card := by
    simpa [card_transpose] using (card_eq_sum_range_rowLen μ.transpose hHeight).symm
  apply (Function.Involutive.injective transpose_transpose)
  rw [transpose_transpose]
  apply rowLen_injective
  funext i
  cases i with
  | zero => rw [rowShape_rowLen, ite_eq_left rfl, hCard]
  | succ i =>
    rw [rowShape_rowLen, ite_eq_right (Nat.succ_ne_zero _),
      rowLen_eq_zero_of_colLen_le (hHeight.trans (Nat.succ_le_succ (Nat.zero_le _)))]

/-- The elementary symmetric polynomial is the Schur polynomial of its
column, including the case where that column exceeds the alphabet. -/
theorem diagramSchurPoly_column_eq_esymm {N : ℕ} {R : Type*} [CommSemiring R] (d : ℕ) :
    diagramSchurPoly N R (rowShape d).transpose = esymm (Fin N) R d := by
  classical
  let D := (rowShape d).transpose
  have hd : D.card = (⊥ : YoungDiagram).card + d := by simp [D, card_transpose]
  have hstrip : D.IsVerticalStrip ⊥ := by
    rw [isVerticalStrip_iff]
    intro i
    simp only [D, rowLen_transpose, rowShape_colLen]
    have hBot : (⊥ : YoungDiagram).rowLen i = 0 := by simp [rowLen_eq_card, row]
    rw [hBot]
    split_ifs <;> omega
  have h := esymm_mul_diagramSchurPoly (N := N) (R := R) (⊥ : YoungDiagram) d
  rw [diagramSchurPoly_bot, mul_one] at h
  rw [h, Finset.sum_eq_single (D.toPartition hd)]
  · rw [ofPartition_toPartition]
  · intro p hp hne
    apply (hne (ofPartition_injective ?_)).elim
    rw [ofPartition_toPartition]
    rw [eq_column_of_isVerticalStrip_bot (Finset.mem_filter.mp hp).2, card_ofPartition]
    simp [D, YoungDiagram.card]
  · intro hn
    exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa only [ofPartition_toPartition] using hstrip⟩)).elim

namespace Horn

theorem rowLen_pi_add_position {n r : ℕ} (I : Finset (Fin n))
    (hI : I.card = r) (j : Fin r) :
    (pi I).rowLen j.rev.val + j.val = (I.orderEmbOfFin hI j).val := by
  subst r
  have h := rowLen_pi I j.rev
  rw [Fin.rev_rev] at h
  have hp := card_compl_filter_lt_position_add I j
  change _ = (position I j).val
  omega

/-- The omitted positions bound the width of the index diagram. -/
theorem pi_rowLen_zero_le {n : ℕ} (I : Finset (Fin n)) :
    (pi I).rowLen 0 ≤ n - I.card := by
  have he : Iᶜ.card = n - I.card := by rw [Finset.card_compl, Fintype.card_fin]
  rw [← he]
  by_contra! h
  obtain ⟨_, hj, _⟩ := (mem_pi I).mp (YoungDiagram.mem_iff_lt_rowLen.mpr h)
  exact (Nat.lt_irrefl _ hj).elim

/-- A diagram in the Grassmannian rectangle determines selected positions by
adding the staircase to the reversed row lengths. -/
theorem exists_pi_eq_of_fits_rectangle {n r : ℕ} (hr : r ≤ n) (D : YoungDiagram)
    (hHeight : D.colLen 0 ≤ r) (hWidth : D.rowLen 0 ≤ n - r) :
    ∃ I : Finset (Fin n), I.card = r ∧ pi I = D := by
  let f (j : Fin r) : Fin n := ⟨D.rowLen j.rev.val + j.val, by
    have h := (D.rowLen_anti 0 j.rev.val (Nat.zero_le _)).trans hWidth
    have hj := j.isLt
    omega⟩
  have hf : StrictMono f := by
    intro i j hij
    have hrow := D.rowLen_anti j.rev.val i.rev.val
      (Fin.rev_le_rev.mpr hij.le)
    change D.rowLen i.rev.val + i.val < D.rowLen j.rev.val + j.val
    exact Nat.add_lt_add_of_le_of_lt hrow hij
  let I := Finset.univ.image f
  have hI : I.card = r := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  have hOrd : f = I.orderEmbOfFin hI := Finset.orderEmbOfFin_unique hI
    (fun j ↦ Finset.mem_image_of_mem f (Finset.mem_univ j)) hf
  refine ⟨I, hI, rowLen_injective (funext fun i ↦ ?_)⟩
  by_cases hi : i < r
  · let j : Fin r := ⟨i, hi⟩
    have hrow := rowLen_pi_add_position I hI j.rev
    rw [← hOrd, Fin.rev_rev] at hrow
    simp only [f, Fin.rev_rev] at hrow
    change (pi I).rowLen i + j.rev.val = D.rowLen i + j.rev.val at hrow
    exact Nat.add_right_cancel hrow
  · rw [rowLen_pi_eq_zero I (by omega), rowLen_eq_zero_of_colLen_le (hHeight.trans (by omega))]

/-- The selected-position index sets are in bijection with the diagrams in
the Grassmannian rectangle. -/
noncomputable def piRectangleEquiv {n r : ℕ} (hr : r ≤ n) :
    {I : Finset (Fin n) // I.card = r} ≃
      {D : YoungDiagram // D.colLen 0 ≤ r ∧ D.rowLen 0 ≤ n - r} :=
  Equiv.ofBijective (fun I ↦ ⟨pi I.val, by
    exact ⟨(pi_colLen_zero_le I.val).trans I.property.le,
      by simpa only [I.property] using pi_rowLen_zero_le I.val⟩⟩)
    ⟨fun I J h ↦ Subtype.ext (eq_of_pi_eq_of_card_eq (congrArg Subtype.val h)
       (I.property.trans J.property.symm)),
      fun D ↦ by
        obtain ⟨I, hI, hPi⟩ := exists_pi_eq_of_fits_rectangle hr D.val D.property.1 D.property.2
        exact ⟨⟨I, hI⟩, Subtype.ext hPi⟩⟩

@[simp]
theorem piRectangleEquiv_apply {n r : ℕ} (hr : r ≤ n)
    (I : {I : Finset (Fin n) // I.card = r}) : (piRectangleEquiv hr I).val = pi I.val := rfl

theorem sum_positions_eq_card_pi_add {n r : ℕ} (I : Finset (Fin n))
    (hI : I.card = r) :
    (∑ j : Fin r, (I.orderEmbOfFin hI j).val) = (pi I).card + ∑ j : Fin r, j.val := by
  have hrows : (pi I).card = ∑ j : Fin r, (pi I).rowLen j.rev.val := by
    rw [YoungDiagram.card_eq_sum_range_rowLen _ ((pi_colLen_zero_le I).trans hI.le),
      ← Fin.sum_univ_eq_sum_range]
    exact (Equiv.sum_comp Fin.revPerm (fun j : Fin r ↦ (pi I).rowLen j.val)).symm
  simp_rw [← rowLen_pi_add_position I hI]
  rw [Finset.sum_add_distrib, hrows]

/-- A vertical strip between two index diagrams increases every selected
position by at most one. -/
theorem isVerticalStrip_pi_iff_positions {n r : ℕ} (I K : Finset (Fin n))
    (hI : I.card = r) (hK : K.card = r) :
    (pi K).IsVerticalStrip (pi I) ↔ ∀ j : Fin r,
      (I.orderEmbOfFin hI j).val ≤ (K.orderEmbOfFin hK j).val ∧
        (K.orderEmbOfFin hK j).val ≤ (I.orderEmbOfFin hI j).val + 1 := by
  constructor
  · intro h j
    have hlo := h.rowLen_le j.rev.val
    have hhi := h.rowLen_le_succ j.rev.val
    have hi := rowLen_pi_add_position I hI j
    have hk := rowLen_pi_add_position K hK j
    omega
  · intro h
    apply YoungDiagram.isVerticalStrip_iff.mpr
    intro j
    by_cases hj : j < r
    · let k : Fin r := ⟨j, hj⟩
      have hi := rowLen_pi_add_position I hI k.rev
      have hk := rowLen_pi_add_position K hK k.rev
      rw [Fin.rev_rev] at hi hk
      rcases h k.rev with ⟨hlo, hhi⟩
      change (pi I).rowLen k.val ≤ (pi K).rowLen k.val ∧
        (pi K).rowLen k.val ≤ (pi I).rowLen k.val + 1
      omega
    · rw [rowLen_pi_eq_zero I (by omega), rowLen_pi_eq_zero K (by omega)]
      exact ⟨le_rfl, Nat.zero_le _⟩

/-- The column Pieri coefficient for Grassmannian index sets is one precisely
when each position increases by at most one and the total increment is the
column size. -/
theorem coefficient_pi_column_eq_ite {n r : ℕ} (I K : Finset (Fin n))
    (hI : I.card = r) (hK : K.card = r) (d : ℕ) :
    open scoped Classical in
    coefficient (pi I) (rowShape d).transpose (pi K) =
      if (∀ j : Fin r, (I.orderEmbOfFin hI j).val ≤ (K.orderEmbOfFin hK j).val ∧
          (K.orderEmbOfFin hK j).val ≤ (I.orderEmbOfFin hI j).val + 1) ∧
        (∑ j : Fin r, ((K.orderEmbOfFin hK j).val - (I.orderEmbOfFin hI j).val)) = d
      then 1 else 0 := by
  classical
  rw [coefficient_column_eq_ite, isVerticalStrip_pi_iff_positions I K hI hK]
  congr 1
  apply propext
  apply and_congr_right
  intro hpos
  rw [Finset.sum_tsub_distrib _ (fun j _ ↦ (hpos j).1), sum_positions_eq_card_pi_add I hI,
    sum_positions_eq_card_pi_add K hK]
  have hle : (pi I).card ≤ (pi K).card := by
    have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ (hpos j).1)
    rw [sum_positions_eq_card_pi_add I hI, sum_positions_eq_card_pi_add K hK] at h
    omega
  omega

end Horn
end QtSelection.LR
