import QtSelection.LR.Horn.Spectra.SchubertIntersectionDuality
import PartitionDivision.TauCeti.Combinatorics.Young.OfRowLens

/-!
# Full-width Pieri in a Grassmannian rectangle

A horizontal strip of full width uses every column exactly once. Its
output starts with a full row followed by the input rows. In the head
flag convention this replaces the final ambient position by the first
and shifts the remaining positions by one.
-/

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private theorem card_eq_sum_colLen_of_width (D : YoungDiagram) {w : ℕ}
    (h : D.rowLen 0 ≤ w) : D.card = ∑ j ∈ Finset.range w, D.colLen j := by
  have hT : D.transpose.colLen 0 ≤ w := by simpa only [YoungDiagram.colLen_transpose] using h
  simpa only [YoungDiagram.card_transpose, YoungDiagram.rowLen_transpose] using
    YoungDiagram.card_eq_sum_range_rowLen D.transpose hT

private theorem colLen_eq_zero_of_width (D : YoungDiagram) {j : ℕ}
    (h : D.rowLen 0 ≤ j) : D.colLen j = 0 := by
  rw [← YoungDiagram.rowLen_transpose]
  apply YoungDiagram.rowLen_eq_zero_of_colLen_le
  rwa [YoungDiagram.colLen_transpose]

/-- A full-width horizontal strip prepends a row of rectangle width,
and requires the original bottom row to be empty. -/
theorem horizontalStrip_maxRow_iff (hp : 0 < p) (B M : SchubertLabel n p) :
    (HorizontalStrip B.val M.val ∧ M.val.card = B.val.card + (n - p)) ↔
      B.val.rowLen (p - 1) = 0 ∧ M.val.rowLen 0 = n - p ∧
        ∀ i : ℕ, M.val.rowLen (i + 1) = B.val.rowLen i := by
  constructor
  · rintro ⟨hStrip, hDegree⟩
    have hSum : (∑ j ∈ Finset.range (n - p), M.val.colLen j) =
        ∑ j ∈ Finset.range (n - p), (B.val.colLen j + 1) := by
      rw [← card_eq_sum_colLen_of_width M.val M.property.2, Finset.sum_add_distrib,
        ← card_eq_sum_colLen_of_width B.val B.property.2]
      simpa using hDegree
    have hCols (j : ℕ) (hj : j < n - p) : M.val.colLen j = B.val.colLen j + 1 := by
      refine le_antisymm (hStrip.2 j) ?_
      by_contra! hlt
      exact (Finset.sum_lt_sum (fun i _ ↦ hStrip.2 i)
        ⟨j, Finset.mem_range.mpr hj, hlt⟩).ne hSum
    have hTop : M.val.rowLen 0 = n - p := by
      refine le_antisymm M.property.2 ?_
      by_contra! hlt
      have hpos : 0 < M.val.colLen (M.val.rowLen 0) := by rw [hCols _ hlt]; omega
      exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hpos))
    have hShift (i : ℕ) : M.val.rowLen (i + 1) = B.val.rowLen i := by
      apply eq_of_forall_lt_iff
      intro j
      rw [← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_iff_lt_rowLen,
        YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen]
      by_cases hj : j < n - p
      · rw [hCols _ hj]
        omega
      · rw [colLen_eq_zero_of_width M.val (M.property.2.trans (Nat.le_of_not_gt hj)),
          colLen_eq_zero_of_width B.val (B.property.2.trans (Nat.le_of_not_gt hj))]
        simp
    have hBottom := hShift (p - 1)
    rw [Nat.sub_add_cancel (Nat.one_le_of_lt hp), YoungDiagram.rowLen_eq_zero_of_colLen_le M.property.1]
      at hBottom
    exact ⟨hBottom.symm, hTop, hShift⟩
  · rintro ⟨hBottom, hTop, hShift⟩
    refine ⟨horizontalStrip_iff_interlacedBy.mpr (YoungDiagram.interlacedBy_iff.mpr ?_), ?_⟩
    · intro i
      refine ⟨(hShift i).le, ?_⟩
      cases i with
      | zero => rw [hTop]; exact B.property.2
      | succ i => rw [hShift]; exact B.val.rowLen_anti _ _ (Nat.le_succ i)
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      change B.val.rowLen r = 0 at hBottom
      rw [YoungDiagram.card_eq_sum_range_rowLen M.val M.property.1,
        YoungDiagram.card_eq_sum_range_rowLen B.val B.property.1,
        Finset.sum_range_succ' M.val.rowLen, Finset.sum_range_succ B.val.rowLen]
      simp only [hTop, hShift, hBottom, add_zero]

/-- An empty bottom row allows exactly one full-width horizontal strip within the rectangle. -/
theorem existsUnique_horizontalStrip_maxRow (hp : 0 < p) (B : SchubertLabel n p)
    (hBottom : B.val.rowLen (p - 1) = 0) :
    ∃! M : SchubertLabel n p, HorizontalStrip B.val M.val ∧ M.val.card = B.val.card + (n - p) := by
  let f (i : Fin p) := if i.val = 0 then n - p else B.val.rowLen (i.val - 1)
  have hf : Antitone f := by
    intro i j hij
    have hv : i.val ≤ j.val := hij
    by_cases hj : j.val = 0
    · have hi : i.val = 0 := by omega
      simp [f, hi, hj]
    by_cases hi : i.val = 0
    · simpa only [f, ite_eq_left hi, ite_eq_right hj] using
        ((B.val.rowLen_anti 0 (j.val - 1) (Nat.zero_le _)).trans B.property.2)
    · simpa only [f, ite_eq_right hi, ite_eq_right hj] using
        B.val.rowLen_anti _ _ (Nat.sub_le_sub_right hv 1)
  let D := YoungDiagram.ofRowLensFin f hf
  have hTop : D.rowLen 0 = n - p := by
    simpa [D, f] using YoungDiagram.rowLen_ofRowLensFin f hf (⟨0, hp⟩ : Fin p)
  let M : SchubertLabel n p := ⟨D, YoungDiagram.colLen_zero_ofRowLensFin_le _ _, hTop.le⟩
  have hHeight : B.val.colLen 0 ≤ p - 1 := by
    by_contra! h
    have hRow := (QtSelection.rowLen_pos_iff_lt_height B.val (p - 1)).mpr h
    omega
  have hShift (i : ℕ) : M.val.rowLen (i + 1) = B.val.rowLen i := by
    change D.rowLen (i + 1) = B.val.rowLen i
    by_cases hi : i + 1 < p
    · have hRow := YoungDiagram.rowLen_ofRowLensFin f hf (⟨i + 1, hi⟩ : Fin p)
      simpa [D, f] using hRow
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.le_of_not_gt hi),
        YoungDiagram.rowLen_eq_zero_of_colLen_le (hHeight.trans (by omega))]
  refine ⟨M, (horizontalStrip_maxRow_iff hp B M).mpr ⟨hBottom, hTop, hShift⟩, ?_⟩
  intro N hN
  obtain ⟨_, hTopN, hShiftN⟩ := (horizontalStrip_maxRow_iff hp B N).mp hN
  apply Subtype.ext
  apply YoungDiagram.rowLen_injective
  funext i
  cases i with
  | zero => exact hTopN.trans hTop.symm
  | succ i => exact (hShiftN i).trans (hShift i).symm

/-- The `i`th head position is its row's complementary length plus `i`. -/
theorem schubertLabelSlots_dual_orderEmb_val (hp : p ≤ n) (B : SchubertLabel n p) (i : Fin p) :
    ((schubertLabelSlots hp (schubertLabelDual hp B)).orderEmbOfFin
      (card_schubertLabelSlots hp (schubertLabelDual hp B)) i).val =
      (n - p - B.val.rowLen i.val) + i.val := by
  have hDual : (schubertLabelDual hp B).val = rectangularComplement p (n - p) B.val := by
    rw [← pi_schubertLabelSlots hp (schubertLabelDual hp B), schubertLabelSlots_dual,
      pi_map_rev_eq_tau, tau_eq_rectangularComplement_pi, pi_schubertLabelSlots, Finset.card_compl,
      Fintype.card_fin, card_schubertLabelSlots]
  have hPos := rowLen_pi_add_position (schubertLabelSlots hp (schubertLabelDual hp B))
    (card_schubertLabelSlots hp (schubertLabelDual hp B)) i
  rw [pi_schubertLabelSlots, hDual, rowLen_rectangularComplement, Fin.rev_rev] at hPos
  exact hPos.symm

private theorem mem_iff_orderEmb (S : Finset (Fin n)) (hS : S.card = p) (x : Fin n) :
    x ∈ S ↔ ∃ i : Fin p, S.orderEmbOfFin hS i = x := by
  constructor
  · intro hx
    have hx' := (Finset.image_orderEmbOfFin_univ S hS).symm ▸ hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx'
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    exact S.orderEmbOfFin_mem hS i

/-- The bottom row is empty exactly when the last ambient position is selected in the head flag. -/
theorem last_mem_schubertLabelSlots_dual_iff (hp : p ≤ n) (hPos : 0 < p) (B : SchubertLabel n p) :
    (⟨n - 1, by omega⟩ : Fin n) ∈ schubertLabelSlots hp (schubertLabelDual hp B) ↔
      B.val.rowLen (p - 1) = 0 := by
  rw [mem_iff_orderEmb _ (card_schubertLabelSlots hp (schubertLabelDual hp B))]
  constructor
  · rintro ⟨i, hi⟩
    have he := (schubertLabelSlots_dual_orderEmb_val hp B i).symm.trans (congrArg Fin.val hi)
    change n - p - B.val.rowLen i.val + i.val = n - 1 at he
    have hWidth := (B.val.rowLen_anti 0 i.val (Nat.zero_le _)).trans B.property.2
    have hiLast : i.val = p - 1 := by omega
    rw [hiLast] at he hWidth
    omega
  · intro h
    let i : Fin p := ⟨p - 1, by omega⟩
    refine ⟨i, Fin.ext ?_⟩
    rw [schubertLabelSlots_dual_orderEmb_val]
    change n - p - B.val.rowLen (p - 1) + (p - 1) = n - 1
    rw [h]
    omega

/-- After the full-width Pieri step, the output's dual head positions
are zero and the shifts by one of the input's head positions below the last. -/
theorem mem_schubertLabelSlots_dual_of_maxRow_iff (hp : p ≤ n) (hPos : 0 < p)
    {B M : SchubertLabel n p} (hStrip : HorizontalStrip B.val M.val)
    (hDegree : M.val.card = B.val.card + (n - p)) (x : Fin n) :
    x ∈ schubertLabelSlots hp (schubertLabelDual hp M) ↔
      x.val = 0 ∨ ∃ y ∈ schubertLabelSlots hp (schubertLabelDual hp B),
        y.val < n - 1 ∧ x.val = y.val + 1 := by
  obtain ⟨hBottom, hTop, hShift⟩ := (horizontalStrip_maxRow_iff hPos B M).mp ⟨hStrip, hDegree⟩
  let SB := schubertLabelSlots hp (schubertLabelDual hp B)
  let SM := schubertLabelSlots hp (schubertLabelDual hp M)
  have hSB : SB.card = p := card_schubertLabelSlots hp (schubertLabelDual hp B)
  have hSM : SM.card = p := card_schubertLabelSlots hp (schubertLabelDual hp M)
  let b := SB.orderEmbOfFin hSB
  let m := SM.orderEmbOfFin hSM
  have hFirst : (m ⟨0, hPos⟩).val = 0 := by
    change (SM.orderEmbOfFin hSM ⟨0, hPos⟩).val = 0
    rw [schubertLabelSlots_dual_orderEmb_val]
    change n - p - M.val.rowLen 0 + 0 = 0
    rw [hTop, Nat.sub_self, Nat.zero_add]
  have hStep (i : ℕ) (hi : i + 1 < p) :
      (m ⟨i + 1, hi⟩).val = (b ⟨i, by omega⟩).val + 1 := by
    change (SM.orderEmbOfFin hSM ⟨i + 1, hi⟩).val = (SB.orderEmbOfFin hSB ⟨i, by omega⟩).val + 1
    rw [schubertLabelSlots_dual_orderEmb_val, schubertLabelSlots_dual_orderEmb_val]
    change n - p - M.val.rowLen (i + 1) + (i + 1) = n - p - B.val.rowLen i + i + 1
    rw [hShift, Nat.add_assoc]
  change x ∈ SM ↔ x.val = 0 ∨ ∃ y ∈ SB, y.val < n - 1 ∧ x.val = y.val + 1
  rw [mem_iff_orderEmb SM hSM]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero => exact Or.inl hFirst
    | succ i =>
      have he := hStep i hi
      refine Or.inr ⟨b ⟨i, by omega⟩, SB.orderEmbOfFin_mem hSB _, ?_, he⟩
      omega
  · rintro (hx | ⟨y, hy, hlt, he⟩)
    · exact ⟨⟨0, hPos⟩, Fin.ext (hFirst.trans hx.symm)⟩
    · obtain ⟨i, rfl⟩ := (mem_iff_orderEmb SB hSB y).mp hy
      have hi : i.val + 1 < p := by
        by_contra! hLast
        have hiVal : i.val = p - 1 := by omega
        change (SB.orderEmbOfFin hSB i).val < n - 1 at hlt
        rw [schubertLabelSlots_dual_orderEmb_val, hiVal, hBottom] at hlt
        omega
      exact ⟨⟨i.val + 1, hi⟩, Fin.ext ((hStep i.val hi).trans he.symm)⟩

end QtSelection.LR.Horn
