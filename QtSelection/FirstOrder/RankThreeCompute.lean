import QtSelection.FirstOrder.Compute
import QtSelection.LR.Horn.RankOnePieri
import QtSelection.LR.Hive.RankThreeCompute

/-!
# First-order sums for partitions with at most three rows
-/

namespace QtSelection.FirstOrder

open YoungDiagram

private def Rows (d : ℕ) :=
  {p : Fin (d + 1) × Fin (d + 1) //
    (p.1 : ℕ) + p.2 ≤ d ∧ p.2 ≤ p.1 ∧ d - p.1 - p.2 ≤ (p.2 : ℕ)}

private instance (d : ℕ) : Fintype (Rows d) :=
  inferInstanceAs (Fintype (Subtype _))

private def Rows.entries {d : ℕ} (p : Rows d) : List ℕ :=
  [p.val.1, p.val.2, d - p.val.1 - p.val.2]

private theorem Rows.sorted {d : ℕ} (p : Rows d) : p.entries.SortedGE := by
  have hb : (p.val.2 : ℕ) ≤ p.val.1 := p.property.2.1
  have hc : d - p.val.1 - p.val.2 ≤ (p.val.2 : ℕ) := p.property.2.2
  simpa [Rows.entries, List.sortedGE_iff_pairwise, and_assoc] using
    And.intro hb (And.intro (hc.trans hb) hc)

private def Rows.diagram {d : ℕ} (p : Rows d) : YoungDiagram :=
  ofRowLens p.entries p.sorted

private theorem Rows.rowLen {d : ℕ} (p : Rows d) (i : Fin 3) :
    p.diagram.rowLen i = p.entries[i] :=
  YoungDiagram.rowLen_ofRowLens (w := p.entries) (hw := p.sorted) ⟨i, i.isLt⟩

private theorem Rows.height {d : ℕ} (p : Rows d) : p.diagram.colLen 0 ≤ 3 := by
  by_contra! h
  exact (by decide : ¬ (3 < (3 : ℕ))) <|
    (YoungDiagram.mem_ofRowLens.mp (YoungDiagram.mem_iff_lt_colLen.mpr h)).1

private theorem card_eq_rowLen_sum_three {D : YoungDiagram} (hD : D.colLen 0 ≤ 3) :
    D.card = D.rowLen 0 + D.rowLen 1 + D.rowLen 2 := by
  rw [← YoungDiagram.sum_rowLens_eq_card]
  have hn : D.colLen 0 = 0 ∨ D.colLen 0 = 1 ∨ D.colLen 0 = 2 ∨ D.colLen 0 = 3 := by omega
  rcases hn with hn | hn | hn | hn
  · have h0 : D.rowLen 0 = 0 := YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)
    have h1 : D.rowLen 1 = 0 := YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)
    have h2 : D.rowLen 2 = 0 := YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)
    simp [YoungDiagram.rowLens, hn, h0, h1, h2]
  · have h1 : D.rowLen 1 = 0 := YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)
    have h2 : D.rowLen 2 = 0 := YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)
    simp [YoungDiagram.rowLens, hn, h1, h2, List.range_succ]
  · have h2 : D.rowLen 2 = 0 := YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)
    simp [YoungDiagram.rowLens, hn, h2, List.range_succ]
  · simp [YoungDiagram.rowLens, hn, List.range_succ, add_assoc]

private theorem Rows.card {d : ℕ} (p : Rows d) : p.diagram.card = d := by
  have h0 := p.rowLen 0
  have h1 := p.rowLen 1
  have h2 := p.rowLen 2
  change p.diagram.rowLen 0 = (p.val.1 : ℕ) at h0
  change p.diagram.rowLen 1 = (p.val.2 : ℕ) at h1
  change p.diagram.rowLen 2 = d - p.val.1 - p.val.2 at h2
  rw [card_eq_rowLen_sum_three p.height, h0, h1, h2]
  have h := p.property.1
  change (p.val.1 : ℕ) + p.val.2 + (d - p.val.1 - p.val.2) = d
  omega

private def Rows.ofDiagram {d : ℕ} (D : YoungDiagram) (hD : D.colLen 0 ≤ 3)
    (hd : D.card = d) : Rows d :=
  let hsum := card_eq_rowLen_sum_three hD
  ⟨(⟨D.rowLen 0, by omega⟩, ⟨D.rowLen 1, by omega⟩),
    by
      have h1 := D.rowLen_anti 0 1 (by decide)
      have h2 := D.rowLen_anti 1 2 (by decide)
      change D.rowLen 0 + D.rowLen 1 ≤ d ∧ D.rowLen 1 ≤ D.rowLen 0 ∧
        d - D.rowLen 0 - D.rowLen 1 ≤ D.rowLen 1
      omega⟩

private theorem Rows.diagram_ofDiagram {d : ℕ} (D : YoungDiagram) (hD : D.colLen 0 ≤ 3)
    (hd : D.card = d) : (Rows.ofDiagram D hD hd).diagram = D := by
  let p := Rows.ofDiagram D hD hd
  have hsum := card_eq_rowLen_sum_three hD
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  change j < p.diagram.rowLen i ↔ j < D.rowLen i
  by_cases hi : i < 3
  · rw [show p.diagram.rowLen i = p.entries[i]'(show i < p.entries.length from hi) from p.rowLen ⟨i, hi⟩]
    interval_cases i
    · rfl
    · rfl
    · change (j < d - D.rowLen 0 - D.rowLen 1 ↔ j < D.rowLen 2); omega
  · rw [YoungDiagram.rowLen_eq_zero_iff.mpr (p.height.trans (Nat.le_of_not_lt hi)),
        YoungDiagram.rowLen_eq_zero_iff.mpr (hD.trans (Nat.le_of_not_lt hi))]

private def Rows.partition {d : ℕ} (p : Rows d) : d.Partition :=
  p.diagram.toPartition p.card

private def rowsEquiv (d : ℕ) : Rows d ≃ {p : d.Partition // (ofPartition p).colLen 0 ≤ 3} where
  toFun p := ⟨p.partition, by simpa only [Rows.partition, ofPartition_toPartition] using p.height⟩
  invFun p := Rows.ofDiagram (ofPartition p.val) p.property (card_ofPartition p.val)
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · exact congrArg (fun D : YoungDiagram ↦ D.rowLen 0) (ofPartition_toPartition p.card) |>.trans (p.rowLen 0)
    · exact congrArg (fun D : YoungDiagram ↦ D.rowLen 1) (ofPartition_toPartition p.card) |>.trans (p.rowLen 1)
  right_inv p := by
    apply Subtype.ext
    apply YoungDiagram.ofPartition_injective
    change ofPartition ((Rows.ofDiagram (ofPartition p.val) p.property (card_ofPartition p.val)).partition) =
      ofPartition p.val
    rw [Rows.partition, ofPartition_toPartition, Rows.diagram_ofDiagram]

private theorem sum_partition_eq_sum_rows {d : ℕ} (f : d.Partition → ℤ)
    (hz : ∀ p, ¬ (ofPartition p).colLen 0 ≤ 3 → f p = 0) :
    (∑ p, f p) = ∑ p : Rows d, f p.partition := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun p : d.Partition ↦ (ofPartition p).colLen 0 ≤ 3)]
  rw [Fintype.sum_eq_zero (fun p : {p : d.Partition // ¬ (ofPartition p).colLen 0 ≤ 3} ↦
    f p.val) (fun p ↦ hz p.val p.property), add_zero]
  exact Fintype.sum_equiv (rowsEquiv d).symm _ _ fun p ↦ by
    rw [← show ((rowsEquiv d) ((rowsEquiv d).symm p)).val = ((rowsEquiv d).symm p).partition from rfl,
      Equiv.apply_symm_apply]


private def diagramRows (D : YoungDiagram) : Fin 3 → ℕ := fun i ↦ D.rowLen i

private def IsRimHookRows (a b : Fin 3 → ℕ) : Prop :=
  (∀ i, b i ≤ a i) ∧ (∃ i, b i < a i) ∧
  (∀ i j k : Fin 3, i ≤ k → k ≤ j → b i < a i → b j < a j → b k < a k) ∧
  (∀ i : Fin 2, b (Fin.castSucc i) < a (Fin.castSucc i) → b i.succ < a i.succ →
    a i.succ = b (Fin.castSucc i) + 1)

private instance (a b : Fin 3 → ℕ) : Decidable (IsRimHookRows a b) := by
  unfold IsRimHookRows
  infer_instance

private theorem isRimHookRows_iff {A B : YoungDiagram} (ha : A.colLen 0 ≤ 3)
    (hb : B.colLen 0 ≤ 3) :
    IsRimHookRows (diagramRows A) (diagramRows B) ↔ A.IsRimHook B := by
  constructor
  · rintro ⟨hLe, ⟨i, hi⟩, hConnected, hSucc⟩
    have hLe' : B ≤ A := by
      intro c hc
      rw [YoungDiagram.mem_iff_lt_rowLen] at hc ⊢
      have h : c.1 < 3 := by
        by_contra! h
        rw [YoungDiagram.rowLen_eq_zero_iff.mpr (hb.trans h)] at hc
        omega
      exact hc.trans_le (hLe ⟨c.1, h⟩)
    refine ⟨hLe', fun he ↦ ?_, ⟨?_⟩, ?_⟩
    · subst B
      exact (lt_irrefl _) hi
    · intro a ha' b hb' k hk
      have getBound {j : ℕ} (hj : B.rowLen j < A.rowLen j) : j < 3 :=
        (YoungDiagram.lt_colLen_zero_of_mem (mem_iff_lt_rowLen.mpr
          ((Nat.zero_le _).trans_lt hj) : (j, 0) ∈ A)).trans_le ha
      exact hConnected ⟨a, getBound ha'⟩ ⟨b, getBound hb'⟩
        ⟨k, hk.2.trans_lt (getBound hb')⟩ hk.1 hk.2 ha' hb'
    · intro a h0 h1
      have hlt : a + 1 < 3 :=
        (YoungDiagram.lt_colLen_zero_of_mem (mem_iff_lt_rowLen.mpr
          ((Nat.zero_le _).trans_lt h1) : (a + 1, 0) ∈ A)).trans_le ha
      exact hSucc ⟨a, by omega⟩ h0 h1
  · intro h
    refine ⟨fun i ↦ QtSelection.rowLen_mono h.le i, ?_, ?_, ?_⟩
    · obtain ⟨c, hc, hc'⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne h.le h.ne)
      have hcLen := YoungDiagram.mem_iff_lt_rowLen.mp hc
      have hcLen' := Nat.le_of_not_gt (fun hp ↦ hc' (YoungDiagram.mem_iff_lt_rowLen.mpr hp))
      exact ⟨⟨c.1, (YoungDiagram.lt_colLen_zero_of_mem hc).trans_le ha⟩, hcLen'.trans_lt hcLen⟩
    · intro i j k hi hj hI hJ
      exact h.ordConnected.out' hI hJ ⟨hi, hj⟩
    · intro i h0 h1
      exact h.rowLen_succ i h0 h1

private def rimSignRows (r upperSize lowerSize : ℕ) (a b : Fin 3 → ℕ) : ℤ :=
  if lowerSize + r = upperSize ∧ IsRimHookRows a b then
    (-1) ^ (((Finset.univ : Finset (Fin 3)).filter (fun i ↦ b i < a i)).card - 1)
  else 0

private theorem rimSignRows_eq (r : ℕ) {d e : ℕ} (A : e.Partition) (B : d.Partition)
    (ha : (ofPartition A).colLen 0 ≤ 3) (hb : (ofPartition B).colLen 0 ≤ 3) :
    rimSignRows r e d (diagramRows (ofPartition A)) (diagramRows (ofPartition B)) = rimSign r A B := by
  classical
  have hCard : (((Finset.univ : Finset (Fin 3)).filter (fun i ↦
      diagramRows (ofPartition B) i < diagramRows (ofPartition A) i)).card) =
      ((ofPartition A).rimHookRows (ofPartition B)).card := by
    rw [← Finset.card_map (f := Fin.valEmbedding)]
    congr 1 with i
    simp only [Finset.mem_map, Fin.valEmbedding_apply, YoungDiagram.mem_rimHookRows, diagramRows]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    · intro hi
      let j : Fin 3 := ⟨i, (YoungDiagram.lt_colLen_zero_of_mem (mem_iff_lt_rowLen.mpr
        ((Nat.zero_le _).trans_lt hi) : (i, 0) ∈ ofPartition A)).trans_le ha⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi⟩, rfl⟩
  unfold rimSignRows rimSign YoungDiagram.rimHookHeight
  rw [hCard]
  by_cases h : d + r = e ∧ (ofPartition A).IsRimHook (ofPartition B)
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, (isRimHookRows_iff ha hb).mpr h.2⟩]
  · rw [ite_eq_right h, ite_eq_right fun hp ↦ h ⟨hp.1, (isRimHookRows_iff ha hb).mp hp.2⟩]

private theorem partition_sum_take_le_three {d : ℕ} (P : d.Partition)
    (hP : (ofPartition P).colLen 0 ≤ 3) (n : ℕ) :
    ((P.parts.sort (· ≥ ·)).take n).sum =
      if n = 0 then 0 else if n = 1 then (ofPartition P).rowLen 0 else
        if n = 2 then (ofPartition P).rowLen 0 + (ofPartition P).rowLen 1 else d := by
  rw [← YoungDiagram.rowLens_ofPartition_eq_sort_parts]
  by_cases hn : n < 3
  · let D := ofPartition P
    change (D.rowLens.take n).sum = _
    have hD : D.colLen 0 = 0 ∨ D.colLen 0 = 1 ∨ D.colLen 0 = 2 ∨ D.colLen 0 = 3 := by
      change (ofPartition P).colLen 0 ≤ 3 at hP
      change D.colLen 0 ≤ 3 at hP
      omega
    have firstZero (h : D.colLen 0 = 0) : D.rowLen 0 = 0 :=
      YoungDiagram.rowLen_eq_zero_iff.mpr h.le
    have secondZero (h : D.colLen 0 ≤ 1) : D.rowLen 1 = 0 :=
      YoungDiagram.rowLen_eq_zero_iff.mpr h
    change (D.rowLens.take n).sum = if n = 0 then 0 else if n = 1 then D.rowLen 0 else
      if n = 2 then D.rowLen 0 + D.rowLen 1 else d
    interval_cases n <;> rcases hD with hD | hD | hD | hD <;>
      simp [YoungDiagram.rowLens, hD, List.range_succ, firstZero, secondZero]
  · have hLen : (ofPartition P).rowLens.length ≤ n := by
      rw [YoungDiagram.length_rowLens]
      omega
    rw [List.take_of_length_le hLen, YoungDiagram.sum_rowLens_eq_card, card_ofPartition]
    split_ifs <;> omega

private def StrictlyDominatesRows (a b : Fin 3 → ℕ) : Prop :=
  b 0 ≤ a 0 ∧ b 0 + b 1 ≤ a 0 + a 1 ∧ (b 0 ≠ a 0 ∨ b 1 ≠ a 1)

private instance (a b : Fin 3 → ℕ) : Decidable (StrictlyDominatesRows a b) := by
  unfold StrictlyDominatesRows
  infer_instance

private theorem strictlyDominatesRows_iff {d : ℕ} (A B : d.Partition)
    (ha : (ofPartition A).colLen 0 ≤ 3) (hb : (ofPartition B).colLen 0 ≤ 3) :
    StrictlyDominatesRows (diagramRows (ofPartition A)) (diagramRows (ofPartition B)) ↔
      TauCeti.StrictlyDominates A B := by
  have hEq : A = B ↔ (ofPartition B).rowLen 0 = (ofPartition A).rowLen 0 ∧
      (ofPartition B).rowLen 1 = (ofPartition A).rowLen 1 := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩
      have he : (⟨A, ha⟩ : {p : d.Partition // (ofPartition p).colLen 0 ≤ 3}) = ⟨B, hb⟩ := by
        apply (rowsEquiv d).symm.injective
        apply Subtype.ext
        exact Prod.ext (Fin.ext h0.symm) (Fin.ext h1.symm)
      exact congrArg Subtype.val he
  rw [TauCeti.strictlyDominates_iff, TauCeti.dominates_iff]
  simp only [partition_sum_take_le_three A ha, partition_sum_take_le_three B hb]
  have hn : A ≠ B ↔ (ofPartition B).rowLen 0 ≠ (ofPartition A).rowLen 0 ∨
      (ofPartition B).rowLen 1 ≠ (ofPartition A).rowLen 1 := hEq.not.trans not_and_or
  rw [hn]
  unfold StrictlyDominatesRows diagramRows
  change (ofPartition B).rowLen 0 ≤ (ofPartition A).rowLen 0 ∧
    (ofPartition B).rowLen 0 + (ofPartition B).rowLen 1 ≤ (ofPartition A).rowLen 0 + (ofPartition A).rowLen 1 ∧
    _ ↔ _
  constructor
  · rintro ⟨h0, h1, hne⟩
    exact ⟨fun n ↦ by split_ifs with he0 he1 he2 <;> first | exact h0 | exact h1 | exact le_rfl, hne⟩
  · rintro ⟨hDom, hne⟩
    exact ⟨by simpa using hDom 1, by simpa using hDom 2, hne⟩


private theorem height_le_of_dominates {d : ℕ} {P Q : d.Partition}
    (h : TauCeti.Dominates P Q) (hQ : (ofPartition Q).colLen 0 ≤ 3) :
    (ofPartition P).colLen 0 ≤ 3 := by
  let p := P.parts.sort (· ≥ ·)
  have hle := (TauCeti.dominates_iff.mp h) 3
  rw [partition_sum_take_le_three Q hQ, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at hle
  have hsum := congrArg List.sum (List.take_append_drop 3 p)
  have hp : p.sum = d := by rw [← Multiset.sum_coe, Multiset.sort_eq, P.parts_sum]
  rw [List.sum_append, hp] at hsum
  change d ≤ (p.take 3).sum at hle
  have hz : (p.drop 3).sum = 0 := by omega
  have hdrop : p.drop 3 = [] := by
    cases hpd : p.drop 3 with
    | nil => rfl
    | cons a t =>
      have hMem : a ∈ p := List.mem_of_mem_drop (by rw [hpd]; simp)
      have hPos := P.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hMem)
      simp [hpd] at hz
      omega
  have hLen := List.length_drop (i := 3) (l := p)
  rw [hdrop, List.length_nil] at hLen
  have hEq : (ofPartition P).colLen 0 = p.length := by rw [colLen_zero_ofPartition, Multiset.length_sort]
  omega

private theorem lrCoeff_zero_of_not_subdiagram {d e : ℕ} (A : d.Partition)
    (B : e.Partition) (C : (d + e).Partition) (h : ¬ ofPartition A ≤ ofPartition C) :
    lrCoeff A B C = 0 := by
  let : IsEmpty (TauCeti.LRTableau (ofPartition A) (ofPartition C) (ofPartition B)) :=
    ⟨fun t ↦ h t.val.le⟩
  rw [lrCoeff, LR.coefficient, Nat.card_of_isEmpty, Nat.cast_zero]

private theorem lrCoeff_zero_of_not_subdiagram_right {d e : ℕ} (A : d.Partition)
    (B : e.Partition) (C : (d + e).Partition) (h : ¬ ofPartition B ≤ ofPartition C) :
    lrCoeff A B C = 0 := by
  let : IsEmpty (TauCeti.LRTableau (ofPartition B) (ofPartition C) (ofPartition A)) :=
    ⟨fun t ↦ h t.val.le⟩
  rw [lrCoeff, LR.coefficient_comm, LR.coefficient, Nat.card_of_isEmpty, Nat.cast_zero]

private theorem lowerGram_eq_zero_of_outer_height {d r : ℕ} (P Q : d.Partition)
    (hP : ¬ (ofPartition P).colLen 0 ≤ 3) (hQ : (ofPartition Q).colLen 0 ≤ 3) :
    lowerGram r P Q = 0 := by
  unfold lowerGram
  rw [ite_eq_right fun h ↦ hP (height_le_of_dominates (TauCeti.strictlyDominates_iff.mp h).1 hQ)]

private theorem rimSign_eq_zero_of_inner_height {d e r : ℕ} (P : e.Partition) (Q : d.Partition)
    (hP : (ofPartition P).colLen 0 ≤ 3) (hQ : ¬ (ofPartition Q).colLen 0 ≤ 3) :
    rimSign r P Q = 0 := by
  unfold rimSign
  rw [ite_eq_right fun h ↦ hQ ((QtSelection.colLen_mono h.2.le 0).trans hP)]

private def Rows.row {d : ℕ} (p : Rows d) : Fin 3 → ℕ := fun i ↦ p.entries[i]

private theorem diagramRows_partition {d : ℕ} (p : Rows d) :
    diagramRows (ofPartition p.partition) = p.row := by
  rw [Rows.partition, ofPartition_toPartition]
  funext i
  exact p.rowLen i

private theorem Rows.partition_height {d : ℕ} (p : Rows d) :
    (ofPartition p.partition).colLen 0 ≤ 3 := by
  simpa only [Rows.partition, ofPartition_toPartition] using p.height

private def rimGramRows (r d : ℕ) (a b : Fin 3 → ℕ) : ℤ :=
  ∑ q : Rows (d - r), rimSignRows r d (d - r) a q.row * rimSignRows r d (d - r) b q.row

private theorem rimGramRows_comm (r d : ℕ) (a b : Fin 3 → ℕ) :
    rimGramRows r d a b = rimGramRows r d b a :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem rimGramRows_eq (r : ℕ) {d : ℕ} (A B : d.Partition)
    (ha : (ofPartition A).colLen 0 ≤ 3) (hb : (ofPartition B).colLen 0 ≤ 3) :
    rimGramRows r d (diagramRows (ofPartition A)) (diagramRows (ofPartition B)) = rimGram r A B := by
  rw [rimGram, sum_partition_eq_sum_rows (fun Q ↦ rimSign r A Q * rimSign r B Q)]
  · unfold rimGramRows
    apply Finset.sum_congr rfl
    intro p _
    rw [← diagramRows_partition p, rimSignRows_eq r A p.partition ha p.partition_height,
      rimSignRows_eq r B p.partition hb p.partition_height]
  · intro Q hQ
    rw [rimSign_eq_zero_of_inner_height A Q ha hQ, zero_mul]

private def lowerGramRows (r d : ℕ) (a b : Fin 3 → ℕ) : ℤ :=
  if StrictlyDominatesRows a b then rimGramRows r d a b else 0

private theorem lowerGramRows_eq (r : ℕ) {d : ℕ} (A B : d.Partition)
    (ha : (ofPartition A).colLen 0 ≤ 3) (hb : (ofPartition B).colLen 0 ≤ 3) :
    lowerGramRows r d (diagramRows (ofPartition A)) (diagramRows (ofPartition B)) = lowerGram r A B := by
  unfold lowerGramRows lowerGram
  rw [rimGramRows_eq r A B ha hb]
  by_cases h : TauCeti.StrictlyDominates A B
  · rw [ite_eq_left h, ite_eq_left ((strictlyDominatesRows_iff A B ha hb).mpr h)]
  · rw [ite_eq_right h, ite_eq_right fun hp ↦ h ((strictlyDominatesRows_iff A B ha hb).mp hp)]

private theorem lrRows_eq {d e : ℕ} (A : d.Partition) (B : e.Partition)
    (C : (d + e).Partition) (ha : (ofPartition A).colLen 0 ≤ 3)
    (hb : (ofPartition B).colLen 0 ≤ 3) (hc : (ofPartition C).colLen 0 ≤ 3) :
    (LR.rankThreeComputeCoefficientRows (diagramRows (ofPartition A)) (diagramRows (ofPartition B))
      (diagramRows (ofPartition C)) : ℤ) = lrCoeff A B C :=
  congrArg Int.ofNat (LR.rankThreeComputeCoefficient_eq _ _ _ ha hb hc)

/-- Sum `f` against the lower Gram row of `a`. The outer sum fixes a diagram that `a` gives
by removing a rim hook, so at most three of its terms are not zero. -/
private def rimHookSum (r d : ℕ) (a : Fin 3 → ℕ) (S : (Fin 3 → ℕ) → Prop) [DecidablePred S]
    (f : (Fin 3 → ℕ) → ℤ) : ℤ :=
  ∑ t : Rows (d - r), let v := rimSignRows r d (d - r) a t.row
    if v = 0 then 0 else v * ∑ q : Rows d,
      if S q.row then (let w := rimSignRows r d (d - r) q.row t.row
        if w = 0 then 0 else w * f q.row) else 0

private theorem rimHookSum_eq (r d : ℕ) (a : Fin 3 → ℕ) (S : (Fin 3 → ℕ) → Prop)
    [DecidablePred S] (f : (Fin 3 → ℕ) → ℤ) :
    rimHookSum r d a S f =
      ∑ q : Rows d, (if S q.row then rimGramRows r d a q.row else 0) * f q.row := by
  have hv (v x : ℤ) : (if v = 0 then 0 else v * x) = v * x := by
    split_ifs with h
    · rw [h, zero_mul]
    · rfl
  simp only [rimHookSum, rimGramRows, hv]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs
  · simp only [Finset.sum_mul, mul_assoc]
  · simp only [mul_zero, zero_mul, Finset.sum_const_zero]

/-- Compute the three first-order sums using row data of the input and output diagrams. -/
def computeRankThreePhiRows (r d e : ℕ) (a b c : Fin 3 → ℕ) : ℤ :=
  if r = 0 ∨ d + e < r then 0 else
    rimHookSum r d a (StrictlyDominatesRows a) (fun q ↦ LR.rankThreeComputeCoefficientRows q b c) +
    rimHookSum r e b (StrictlyDominatesRows b) (fun q ↦ LR.rankThreeComputeCoefficientRows a q c) -
    rimHookSum r (d + e) c (StrictlyDominatesRows · c)
      (fun p ↦ LR.rankThreeComputeCoefficientRows a b p)

private theorem phiRows_eq (r : ℕ) {d e : ℕ} (A : d.Partition) (B : e.Partition)
    (C : (d + e).Partition) (ha : (ofPartition A).colLen 0 ≤ 3)
    (hb : (ofPartition B).colLen 0 ≤ 3) (hc : (ofPartition C).colLen 0 ≤ 3) :
    computeRankThreePhiRows r d e (diagramRows (ofPartition A)) (diagramRows (ofPartition B)) (diagramRows (ofPartition C)) =
      phi r A B C := by
  classical
  by_cases hr : r = 0
  · simp [computeRankThreePhiRows, phi, hr]
  by_cases hSize : d + e < r
  · rw [phi_eq_zero_of_gt hSize]
    simp [computeRankThreePhiRows, hSize]
  rw [phi, computeRankThreePhiRows, ite_eq_right hr, ite_eq_right (by omega : ¬ (r = 0 ∨ d + e < r))]
  rw [sum_partition_eq_sum_rows (fun Q ↦ lowerGram r A Q * lrCoeff Q B C) (fun Q hQ ↦ by
    rw [lrCoeff_zero_of_not_subdiagram Q B C (fun h ↦ hQ ((QtSelection.colLen_mono h 0).trans hc)),
      mul_zero])]
  rw [sum_partition_eq_sum_rows (fun Q ↦ lowerGram r B Q * lrCoeff A Q C) (fun Q hQ ↦ by
    rw [lrCoeff_zero_of_not_subdiagram_right A Q C (fun h ↦ hQ ((QtSelection.colLen_mono h 0).trans hc)),
      mul_zero])]
  rw [sum_partition_eq_sum_rows (fun P ↦ lrCoeff A B P * lowerGram r P C) (fun P hP ↦ by
    rw [lowerGram_eq_zero_of_outer_height P C hP hc, mul_zero])]
  rw [rimHookSum_eq, rimHookSum_eq, rimHookSum_eq]
  congr 1
  · refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ ↦ ?_) (Finset.sum_congr rfl fun q _ ↦ ?_)
    · rw [← diagramRows_partition q]
      exact congrArg₂ (· * ·) (lowerGramRows_eq r A q.partition ha q.partition_height)
        (lrRows_eq q.partition B C q.partition_height hb hc)
    · rw [← diagramRows_partition q]
      exact congrArg₂ (· * ·) (lowerGramRows_eq r B q.partition hb q.partition_height)
        (lrRows_eq A q.partition C ha q.partition_height hc)
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← diagramRows_partition p, rimGramRows_comm, mul_comm]
    exact congrArg₂ (· * ·) (lrRows_eq A B p.partition ha hb p.partition_height)
      (lowerGramRows_eq r p.partition C p.partition_height hc)

/-- The row evaluator agrees with the first-order integer `diagramPhi` when
the three row vectors are the rows of a homogeneous diagram triple. -/
theorem computeRankThreePhiRows_eq_diagramPhi (r : ℕ) (lam mu nu : YoungDiagram)
    (hLam : lam.colLen 0 ≤ 3) (hMu : mu.colLen 0 ≤ 3) (hNu : nu.colLen 0 ≤ 3)
    (hSize : nu.card = lam.card + mu.card) :
    computeRankThreePhiRows r lam.card mu.card (fun i ↦ lam.rowLen i) (fun i ↦ mu.rowLen i)
      (fun i ↦ nu.rowLen i) = diagramPhi r lam mu nu := by
  change computeRankThreePhiRows r lam.card mu.card (diagramRows lam) (diagramRows mu)
    (diagramRows nu) = diagramPhi r lam mu nu
  rw [diagramPhi_eq_phi r _ _ _ rfl rfl hSize]
  simpa only [ofPartition_toPartition] using
    phiRows_eq r (lam.toPartition rfl) (mu.toPartition rfl) (nu.toPartition hSize)
      (by simpa only [ofPartition_toPartition] using hLam)
      (by simpa only [ofPartition_toPartition] using hMu)
      (by simpa only [ofPartition_toPartition] using hNu)

end QtSelection.FirstOrder
