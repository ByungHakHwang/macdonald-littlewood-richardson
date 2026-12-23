import QtSelection.Diagram
import QtSelection.LR.Hive.Measure.ExitFibre
import QtSelection.LR.Hive.Measure.BoundaryWord
import QtSelection.LR.Hive.Bridge
import QtSelection.LR.Hive.Real

/-!
# Attachment points of a lattice measure

The positive coordinates run from A to B, B to C, and C to A.
The diagonal exit array is indexed from A, so its coordinate is
reversed when counting attachment points.
-/

namespace QtSelection.LR.Hive.BoundaryWord


end QtSelection.LR.Hive.BoundaryWord

namespace QtSelection.LR.Hive.Measure

/-- A side and a positive coordinate, represented by a zero-based index. -/
abbrev AttachmentIndex (n : ℕ) := Role × Fin n

namespace AttachmentIndex

variable {n : ℕ}

/-- The boundary vertex at the positive side coordinate. -/
def vertex : AttachmentIndex n → Vertex n
  | (.left, i) => Vertex.chart n 0 (i.val + 1) (Nat.zero_le _) i.isLt
  | (.right, i) => Vertex.chart n (i.val + 1) n i.isLt le_rfl
  | (.output, i) => Vertex.chart n (n - (i.val + 1)) (n - (i.val + 1)) le_rfl (Nat.sub_le _ _)

/-- The positive side coordinate, measured from that side's initial corner. -/
def coordinate (a : AttachmentIndex n) : ℕ := a.2.val + 1

/-- The exterior ray at the indexed positive side coordinate. -/
def rayIndex : AttachmentIndex n → DensityIndex n
  | (.left, i) => .rayLeft (i.val + 1) i.isLt
  | (.right, i) => .rayRight (i.val + 1) i.isLt
  | (.output, i) => .rayDiagonal (n - (i.val + 1)) (Nat.sub_le _ _)

/-- Every boundary vertex has positive coordinate on at most one side. -/
theorem vertex_injective : Function.Injective (vertex (n := n)) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  have hj := congrArg (fun p : Vertex n ↦ p.val.1.val) h
  have hi := congrArg (fun p : Vertex n ↦ p.val.2.val) h
  have hI := i.isLt
  have hJ := j.isLt
  cases a <;> cases b <;> simp only [vertex, Vertex.chart] at hj hi
  all_goals
    first
    | exact congrArg (Prod.mk _) (Fin.ext (by omega))
    | omega

end AttachmentIndex

namespace LatticeDensities

variable {n : ℕ}

/-- Read the exit density on the side at the positive coordinate. -/
def attachmentRead {R : Type*} (d : LatticeDensities R) : AttachmentIndex n → R
  | (.left, i) => d.leftExit (i.val + 1)
  | (.right, i) => d.rightExit (i.val + 1)
  | (.output, i) => d.diagonalExit (n - (i.val + 1))

theorem attachmentRead_eq_atIndex {R : Type*} (d : LatticeDensities R) (a : AttachmentIndex n) :
    d.attachmentRead a = d.atIndex a.rayIndex := by
  obtain ⟨r, i⟩ := a
  cases r <;> rfl

/-- Positive-density rays at positive coordinates are attachment points. -/
noncomputable def attachmentIndices (n : ℕ) (d : LatticeDensities ℝ) :
    Finset (AttachmentIndex n) := by
  classical
  exact Finset.univ.filter fun a ↦ 0 < d.attachmentRead a

@[simp] theorem mem_attachmentIndices (d : LatticeDensities ℝ) (a : AttachmentIndex n) :
    a ∈ d.attachmentIndices n ↔ 0 < d.attachmentRead a := by
  classical
  simp [attachmentIndices]

/-- The number of attachment points of the lattice measure. -/
noncomputable def attachmentCount (n : ℕ) (d : LatticeDensities ℝ) : ℕ :=
  (d.attachmentIndices n).card

/-- The actual boundary vertices counted by the attachment count. -/
noncomputable def attachmentVertices (n : ℕ) (d : LatticeDensities ℝ) : Finset (Vertex n) :=
  (d.attachmentIndices n).map ⟨AttachmentIndex.vertex, AttachmentIndex.vertex_injective⟩

@[simp] theorem card_attachmentVertices (n : ℕ) (d : LatticeDensities ℝ) :
    (d.attachmentVertices n).card = d.attachmentCount n := by
  simp [attachmentVertices, attachmentCount]

end LatticeDensities

/-- Indices where the padded row lengths strictly decrease. -/
def strictRowDrops (μ : YoungDiagram) (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ μ.rowLen (i.val + 1) < μ.rowLen i.val

@[simp] theorem mem_strictRowDrops (μ : YoungDiagram) {n : ℕ} (i : Fin n) :
    i ∈ strictRowDrops μ n ↔ μ.rowLen (i.val + 1) < μ.rowLen i.val := by
  simp [strictRowDrops]

/-- Strict row drops are in bijection with cells of hook shape (0,0). -/
theorem card_strictRowDrops (μ : YoungDiagram) {n : ℕ} (hn : μ.colLen 0 ≤ n) :
    (strictRowDrops μ n).card = cornerCount μ := by
  rw [← hookMultiplicity_zero_zero, hookMultiplicity]
  refine Finset.card_nbij (fun (i : Fin n) ↦ (i.val, μ.rowLen i.val - 1)) ?_ ?_ ?_
  · intro i hi
    have hDrop := (mem_strictRowDrops μ i).mp hi
    have hc : (i.val, μ.rowLen i.val - 1) ∈ μ :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    apply Finset.mem_filter.mpr
    exact ⟨hc, (hook_eq_zero_zero_iff hc).mpr ⟨by omega, by omega⟩⟩
  · intro i _ j _ he
    exact Fin.ext (congrArg Prod.fst he)
  · rintro ⟨i, j⟩ hij
    obtain ⟨hCell, hHook⟩ := Finset.mem_filter.mp hij
    have hPos : 0 < μ.rowLen i := Nat.zero_le j |>.trans_lt (YoungDiagram.mem_iff_lt_rowLen.mp hCell)
    have hi : i < n := ((rowLen_pos_iff_lt_height μ i).mp hPos).trans_le hn
    obtain ⟨hEnd, hNext⟩ := (hook_eq_zero_zero_iff hCell).mp hHook
    have hDrop : μ.rowLen (i + 1) < μ.rowLen i := by omega
    refine ⟨⟨i, hi⟩, (mem_strictRowDrops μ _).mpr hDrop, Prod.ext rfl ?_⟩
    change μ.rowLen i - 1 = j
    omega


namespace LatticeDensities

/-- Positive attachment coordinates on an indicated side. -/
noncomputable def sideAttachmentIndices (n : ℕ) (d : LatticeDensities ℝ) (r : Role) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ 0 < d.attachmentRead (r, i)

@[simp] theorem mem_sideAttachmentIndices {n : ℕ} (d : LatticeDensities ℝ) (r : Role) (i : Fin n) :
    i ∈ d.sideAttachmentIndices n r ↔ 0 < d.attachmentRead (r, i) := by
  classical
  simp [sideAttachmentIndices]

theorem attachmentCount_eq_sum_sides (n : ℕ) (d : LatticeDensities ℝ) :
    d.attachmentCount n = (d.sideAttachmentIndices n .left).card +
      (d.sideAttachmentIndices n .right).card + (d.sideAttachmentIndices n .output).card := by
  classical
  rw [attachmentCount, attachmentIndices, Finset.card_filter, Fintype.sum_prod_type]
  change (∑ r ∈ Role.all, _) = _
  simp only [sideAttachmentIndices, Finset.card_filter]
  simp [Role.all, add_assoc]

end LatticeDensities

section ShapeBoundary

variable {n : ℕ} {f : Vertex n → ℝ} {lam mu nu : YoungDiagram}

theorem leftPart_succ_eq_rowLen
    (hb : Hive.boundaryMap f = Hive.realBoundary (Hive.shapeBoundary n lam mu nu))
    (hHeight : lam.colLen 0 ≤ n) (i : ℕ) :
    leftPart f (i + 1) = lam.rowLen i := by
  by_cases hi : i < n
  · have hRange : 0 < i + 1 ∧ i + 1 ≤ n := ⟨Nat.succ_pos _, hi⟩
    have h := congrFun (congrArg Prod.fst hb) ⟨i, hi⟩
    rw [leftPart, ite_eq_left hRange, Nat.add_sub_cancel, valueAt_chart f (Nat.zero_le _) hRange.2,
      valueAt_chart f (Nat.zero_le _) hi.le]
    exact h
  · have hRange : ¬ (0 < i + 1 ∧ i + 1 ≤ n) := by omega
    rw [leftPart, ite_eq_right hRange, rowLen_eq_zero_of_height lam (hHeight.trans (Nat.le_of_not_lt hi))]
    simp

theorem rightPart_succ_eq_rowLen
    (hb : Hive.boundaryMap f = Hive.realBoundary (Hive.shapeBoundary n lam mu nu))
    (hHeight : mu.colLen 0 ≤ n) (i : ℕ) :
    rightPart f (i + 1) = mu.rowLen i := by
  by_cases hi : i < n
  · have hRange : 0 < i + 1 ∧ i + 1 ≤ n := ⟨Nat.succ_pos _, hi⟩
    have h := congrFun (congrArg (fun b : HiveBoundary n ℝ ↦ b.2.1) hb) ⟨i, hi⟩
    rw [rightPart, ite_eq_left hRange, Nat.add_sub_cancel, valueAt_chart f hRange.2 le_rfl,
      valueAt_chart f hi.le le_rfl]
    exact h
  · have hRange : ¬ (0 < i + 1 ∧ i + 1 ≤ n) := by omega
    rw [rightPart, ite_eq_right hRange, rowLen_eq_zero_of_height mu (hHeight.trans (Nat.le_of_not_lt hi))]
    simp

theorem outputPart_succ_eq_rowLen
    (hb : Hive.boundaryMap f = Hive.realBoundary (Hive.shapeBoundary n lam mu nu))
    (hHeight : nu.colLen 0 ≤ n) (i : ℕ) :
    outputPart f (i + 1) = nu.rowLen i := by
  by_cases hi : i < n
  · have hRange : 0 < i + 1 ∧ i + 1 ≤ n := ⟨Nat.succ_pos _, hi⟩
    have h := congrFun (congrArg (fun b : HiveBoundary n ℝ ↦ b.2.2) hb) ⟨i, hi⟩
    rw [outputPart, ite_eq_left hRange, Nat.add_sub_cancel, valueAt_chart f le_rfl hRange.2,
      valueAt_chart f le_rfl hi.le]
    exact h
  · have hRange : ¬ (0 < i + 1 ∧ i + 1 ≤ n) := by omega
    rw [outputPart, ite_eq_right hRange, rowLen_eq_zero_of_height nu (hHeight.trans (Nat.le_of_not_lt hi))]
    simp

/-- The positive AB exit coordinates are the strict drops of the first input. -/
theorem left_attachments_eq_strictRowDrops
    (hb : Hive.boundaryMap f = Hive.realBoundary (Hive.shapeBoundary n lam mu nu))
    (hHeight : lam.colLen 0 ≤ n) :
    ((LatticeDensities.fromLabels f).sideAttachmentIndices n .left) = strictRowDrops lam n := by
  ext i
  rw [LatticeDensities.mem_sideAttachmentIndices, mem_strictRowDrops]
  change 0 < leftRay f (i.val + 1) ↔ _
  rw [leftRay, ite_eq_right (Nat.succ_ne_zero _), leftPart_succ_eq_rowLen hb hHeight,
    leftPart_succ_eq_rowLen hb hHeight, sub_pos]
  exact Nat.cast_lt (α := ℝ)

/-- The positive BC exit coordinates are the strict drops of the second input. -/
theorem right_attachments_eq_strictRowDrops
    (hb : Hive.boundaryMap f = Hive.realBoundary (Hive.shapeBoundary n lam mu nu))
    (hHeight : mu.colLen 0 ≤ n) :
    ((LatticeDensities.fromLabels f).sideAttachmentIndices n .right) = strictRowDrops mu n := by
  ext i
  rw [LatticeDensities.mem_sideAttachmentIndices, mem_strictRowDrops]
  change 0 < rightRay f (i.val + 1) ↔ _
  rw [rightRay, ite_eq_right (Nat.succ_ne_zero _), rightPart_succ_eq_rowLen hb hHeight,
    rightPart_succ_eq_rowLen hb hHeight, sub_pos]
  exact Nat.cast_lt (α := ℝ)

private theorem output_attachment_iff
    (hb : Hive.boundaryMap f = Hive.realBoundary (Hive.shapeBoundary n lam mu nu))
    (hHeight : nu.colLen 0 ≤ n) (i : Fin n) :
    i ∈ (LatticeDensities.fromLabels f).sideAttachmentIndices n .output ↔
      0 < n - (i.val + 1) ∧ nu.rowLen (n - (i.val + 1)) < nu.rowLen (n - (i.val + 1) - 1) := by
  rw [LatticeDensities.mem_sideAttachmentIndices]
  change 0 < diagonalRay f (n - (i.val + 1)) ↔ _
  generalize h : n - (i.val + 1) = k
  cases k with
  | zero => simp [diagonalRay]
  | succ k =>
    rw [diagonalRay, ite_eq_right (Nat.succ_ne_zero _), outputPart_succ_eq_rowLen hb hHeight,
      outputPart_succ_eq_rowLen hb hHeight, sub_pos, Nat.cast_lt]
    simp

/-- CA reverses the output indices and omits the last row drop. -/
theorem card_output_attachments_eq_card_nonlast_drops
    (hb : Hive.boundaryMap f = Hive.realBoundary (Hive.shapeBoundary n lam mu nu))
    (hHeight : nu.colLen 0 ≤ n) :
    ((LatticeDensities.fromLabels f).sideAttachmentIndices n .output).card =
      ((strictRowDrops nu n).filter fun i ↦ i.val + 1 < n).card := by
  let index (i : Fin n) : Fin n := ⟨n - (i.val + 1) - 1, by have := i.isLt; omega⟩
  have rev (i : Fin n) (hi : i.val + 1 < n) :
      n - ((index i).val + 1) = i.val + 1 := by
    dsimp [index]
    omega
  have invol (i : Fin n) (hi : i.val + 1 < n) : index (index i) = i :=
    Fin.ext (by
      change n - ((index i).val + 1) - 1 = i.val
      rw [rev i hi, Nat.add_sub_cancel])
  refine Finset.card_nbij' index index ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hPos, hDrop⟩ := (output_attachment_iff hb hHeight i).mp hi
    have hStep : n - (i.val + 1) - 1 + 1 = n - (i.val + 1) := by omega
    refine Finset.mem_filter.mpr ⟨(mem_strictRowDrops nu _).mpr ?_, ?_⟩
    · simpa only [index, hStep] using hDrop
    · change n - (i.val + 1) - 1 + 1 < n
      omega
  · intro i hi
    obtain ⟨hDrop, hLt⟩ := Finset.mem_filter.mp hi
    apply (output_attachment_iff hb hHeight _).mpr
    rw [rev i hLt, Nat.add_sub_cancel]
    exact ⟨Nat.succ_pos _, (mem_strictRowDrops nu i).mp hDrop⟩
  · intro i hi
    have hPos := ((output_attachment_iff hb hHeight i).mp hi).1
    exact invol i (by omega)
  · intro i hi
    exact invol i (Finset.mem_filter.mp hi).2

/-- For a labelling with the padded boundary of three diagrams whose output has exactly
`n > 0` rows, the attachment count of its lattice measure is one less than the total
number of corners of the three diagrams. -/
theorem attachmentCount_add_one_eq_cornerCounts
    (hb : Hive.boundaryMap f = Hive.realBoundary (Hive.shapeBoundary n lam mu nu))
    (hLam : lam.colLen 0 ≤ n) (hMu : mu.colLen 0 ≤ n)
    (hNu : nu.colLen 0 = n) (hn : 0 < n) :
    (LatticeDensities.fromLabels f).attachmentCount n + 1 =
      cornerCount lam + cornerCount mu + cornerCount nu := by
  rw [LatticeDensities.attachmentCount_eq_sum_sides, left_attachments_eq_strictRowDrops hb hLam,
    right_attachments_eq_strictRowDrops hb hMu, card_strictRowDrops lam hLam, card_strictRowDrops mu hMu,
    card_output_attachments_eq_card_nonlast_drops hb hNu.le]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hLast : Fin.last k ∈ strictRowDrops nu (k + 1) := by
    rw [mem_strictRowDrops, Fin.val_last, rowLen_eq_zero_of_height nu hNu.le]
    exact (rowLen_pos_iff_lt_height nu k).mpr (by simpa only [hNu] using Nat.lt_succ_self k)
  have nonlast (i : Fin (k + 1)) : i.val + 1 < k + 1 ↔ i ≠ Fin.last k :=
    Nat.succ_lt_succ_iff.trans Fin.lt_last_iff_ne_last
  rw [Finset.filter_congr (fun i _ => nonlast i), Finset.filter_ne', Nat.add_assoc,
    Finset.card_erase_add_one hLast, card_strictRowDrops nu hNu.le]


/-- The attachment formula also holds at size zero, with natural subtraction. -/
theorem attachmentCount_eq_cornerCounts_sub_one
    (hb : Hive.boundaryMap f = Hive.realBoundary (Hive.shapeBoundary n lam mu nu))
    (hLam : lam.colLen 0 ≤ n) (hMu : mu.colLen 0 ≤ n) (hNu : nu.colLen 0 = n) :
    (LatticeDensities.fromLabels f).attachmentCount n =
      cornerCount lam + cornerCount mu + cornerCount nu - 1 := by
  cases n with
  | zero =>
    have hLam' := card_strictRowDrops lam hLam
    have hMu' := card_strictRowDrops mu hMu
    have hNu' := card_strictRowDrops nu hNu.le
    simp only [strictRowDrops, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty] at hLam' hMu' hNu'
    simp [LatticeDensities.attachmentCount, LatticeDensities.attachmentIndices, ← hLam', ← hMu', ← hNu']
  | succ n =>
    have hc := attachmentCount_add_one_eq_cornerCounts hb hLam hMu hNu (Nat.succ_pos n)
    omega

end ShapeBoundary

end QtSelection.LR.Hive.Measure
