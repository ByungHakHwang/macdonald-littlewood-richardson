import QtSelection.LR.Hive.Measure.Dual.ExitMultiplicity
import QtSelection.LR.Hive.Measure.Dual.BoundaryBlocks
import QtSelection.LR.Hive.Measure.AttachmentDirections

/-!
# Attachment coordinates of the reflected deflation

A deflated unit boundary edge exits at its primal row length. For each
actual attachment of the reflected native hive, select one row with this
length. Its value on a signed primal direction gives a linear coordinate
map that also records the side length.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone

variable {m n : ℕ} {g : Hive m ℝ} {h : Hive n ℝ}

/-- The fixed source and reflected boundary diagrams of a deflation. -/
structure ReflectedBoundaryMatch (g : Hive m ℝ) (h : Hive n ℝ) where
  lam : YoungDiagram
  mu : YoungDiagram
  nu : YoungDiagram
  sourceLeftFits : lam.colLen 0 ≤ m
  sourceRightFits : mu.colLen 0 ≤ m
  sourceOutputHeight : nu.colLen 0 = m
  dualLeftFits : mu.rowLen 0 ≤ n
  dualRightFits : lam.rowLen 0 ≤ n
  dualOutputHeight : nu.rowLen 0 = n
  sourceBoundary : boundaryMap g.val = realBoundary (shapeBoundary m lam mu nu)
  dualBoundary :
    boundaryMap h.val = realBoundary (shapeBoundary n mu.transpose lam.transpose nu.transpose)

/-- Read the source side corresponding to an oriented reflected side. -/
def sourceSide : Role → EdgeOrientation
  | .left => .horizontal
  | .right => .vertical
  | .output => .diagonal

/-- Use the underlying lattice index of the ray at the attachment. -/
def rawAttachmentCoordinate (a : AttachmentIndex n) : ℕ :=
  match a.1 with
  | .left | .right => a.2.val + 1
  | .output => n - (a.2.val + 1)

namespace ReflectedBoundaryMatch

variable (B : ReflectedBoundaryMatch g h)

/-- The diagram whose rows give the positions on a given reflected side. -/
def sourceShape : Role → YoungDiagram
  | .left => B.mu
  | .right => B.lam
  | .output => B.nu

theorem rowPart_eq (d : Role) (i : ℕ) :
    boundaryRowPart g.val (sourceSide d) i = (B.sourceShape d).rowLen i := by
  cases d with
  | left => exact rightPart_succ_eq_rowLen B.sourceBoundary B.sourceRightFits i
  | right => exact leftPart_succ_eq_rowLen B.sourceBoundary B.sourceLeftFits i
  | output => exact outputPart_succ_eq_rowLen B.sourceBoundary B.sourceOutputHeight.le i

theorem attachmentRead_eq_count (a : AttachmentIndex n) :
    (LatticeDensities.fromLabels h.val).attachmentRead a =
      (paddedRowMultiplicity m (B.sourceShape a.1) (rawAttachmentCoordinate a) : ℝ) := by
  have he := exits_of_conjugate_boundary_eq_paddedRowMultiplicities B.sourceOutputHeight
    B.sourceLeftFits B.sourceRightFits B.dualRightFits B.dualLeftFits B.dualOutputHeight.le B.dualBoundary
  rcases a with ⟨r, i⟩
  cases r
  · exact congrFun (congrArg Prod.fst he) (i.val + 1)
  · exact congrFun (congrArg (Prod.fst ∘ Prod.snd) he) (i.val + 1)
  · exact congrFun (congrArg (Prod.snd ∘ Prod.snd) he) (n - (i.val + 1))

/-- The reflected exit arrays are the multiplicities of source row lengths. -/
theorem exits_eq_rowMultiplicities :
    (LatticeDensities.fromLabels h.val).exits =
      (fun k ↦ (paddedRowMultiplicity m B.mu k : ℝ),
        fun k ↦ (paddedRowMultiplicity m B.lam k : ℝ),
        fun k ↦ (paddedRowMultiplicity m B.nu k : ℝ)) :=
  exits_of_conjugate_boundary_eq_paddedRowMultiplicities B.sourceOutputHeight
    B.sourceLeftFits B.sourceRightFits B.dualRightFits B.dualLeftFits B.dualOutputHeight.le B.dualBoundary

/-- Read an exit without reversing its raw lattice coordinate. -/
def rayRead (D : LatticeDensities ℝ) (r : Role) (k : ℕ) : ℝ :=
  match r with
  | .left => D.leftExit k
  | .right => D.rightExit k
  | .output => D.diagonalExit k

theorem rayRead_eq_count (r : Role) (k : ℕ) :
    rayRead (LatticeDensities.fromLabels h.val) r k =
      (paddedRowMultiplicity m (B.sourceShape r) k : ℝ) := by
  cases r
  · exact congrFun (congrArg Prod.fst B.exits_eq_rowMultiplicities) k
  · exact congrFun (congrArg (Prod.fst ∘ Prod.snd) B.exits_eq_rowMultiplicities) k
  · exact congrFun (congrArg (Prod.snd ∘ Prod.snd) B.exits_eq_rowMultiplicities) k

/-- Each positive reflected ray is contributed by an actual source row. -/
theorem exists_sourceRow_of_ray_pos {r : Role} {k : ℕ}
    (hp : 0 < rayRead (LatticeDensities.fromLabels h.val) r k) :
    ∃ i : Fin m, (B.sourceShape r).rowLen i.val = k := by
  classical
  rw [B.rayRead_eq_count] at hp
  have hpNat : 0 < paddedRowMultiplicity m (B.sourceShape r) k := by exact_mod_cast hp
  unfold paddedRowMultiplicity at hpNat
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpNat
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

private theorem exists_row_at_attachment
    (a : {a // a ∈ (LatticeDensities.fromLabels h.val).attachmentIndices n}) :
    ∃ k : Fin m, (B.sourceShape a.val.1).rowLen k.val = rawAttachmentCoordinate a.val := by
  classical
  have hp := (LatticeDensities.mem_attachmentIndices _ _).mp a.property
  rw [B.attachmentRead_eq_count] at hp
  have hpNat : 0 < paddedRowMultiplicity m (B.sourceShape a.val.1) (rawAttachmentCoordinate a.val) :=
    by exact_mod_cast hp
  unfold paddedRowMultiplicity at hpNat
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hpNat
  exact ⟨k, (Finset.mem_filter.mp hk).2⟩

/-- Select a source row of the correct length for each actual attachment. -/
noncomputable def attachmentRow
    (a : {a // a ∈ (LatticeDensities.fromLabels h.val).attachmentIndices n}) : Fin m :=
  Classical.choose (B.exists_row_at_attachment a)

theorem attachmentRow_spec
    (a : {a // a ∈ (LatticeDensities.fromLabels h.val).attachmentIndices n}) :
    boundaryRowPart g.val (sourceSide a.val.1) (B.attachmentRow a).val =
      (rawAttachmentCoordinate a.val : ℝ) := by
  rw [B.rowPart_eq]
  exact_mod_cast (Classical.choose_spec (B.exists_row_at_attachment a))

private def sideLengthLinear (hm : 0 < m) : (Vertex m → ℝ) →ₗ[ℝ] ℝ :=
  boundaryRowPartLinear .diagonal (⟨0, hm⟩ : Fin m)

private noncomputable def positionCoordinateLinear (hm : 0 < m)
    (a : {a // a ∈ (LatticeDensities.fromLabels h.val).attachmentIndices n}) :
    (Vertex m → ℝ) →ₗ[ℝ] ℝ :=
  match a.val.1 with
  | .left => boundaryRowPartLinear .horizontal (B.attachmentRow a)
  | .right => boundaryRowPartLinear .vertical (B.attachmentRow a)
  | .output => sideLengthLinear hm - boundaryRowPartLinear .diagonal (B.attachmentRow a)

/-- The concrete map of active source directions to side length and
attachment positions of the reflected deflation. -/
noncomputable def attachmentPositionMap (hm : 0 < m) :
    activeKernel (hiveConstraint m) g.val →ₗ[ℝ]
      (ℝ × ({a // a ∈ (LatticeDensities.fromLabels h.val).attachmentIndices n} → ℝ)) :=
  ((sideLengthLinear hm).comp (activeKernel (hiveConstraint m) g.val).subtype).prod
    (LinearMap.pi fun a ↦ (B.positionCoordinateLinear hm a).comp
      (activeKernel (hiveConstraint m) g.val).subtype)

@[simp] theorem attachmentPositionMap_fst (hm : 0 < m)
    (w : activeKernel (hiveConstraint m) g.val) :
    (B.attachmentPositionMap hm w).1 = boundaryRowPart w.val .diagonal 0 := by
  simp [attachmentPositionMap, sideLengthLinear]

theorem attachmentPositionMap_snd (hm : 0 < m) (w : activeKernel (hiveConstraint m) g.val)
    (a : {a // a ∈ (LatticeDensities.fromLabels h.val).attachmentIndices n}) :
    (B.attachmentPositionMap hm w).2 a =
      match a.val.1 with
      | .left => boundaryRowPart w.val .horizontal (B.attachmentRow a).val
      | .right => boundaryRowPart w.val .vertical (B.attachmentRow a).val
      | .output => boundaryRowPart w.val .diagonal 0 -
          boundaryRowPart w.val .diagonal (B.attachmentRow a).val := by
  cases hRole : a.val.1 <;>
    simp [attachmentPositionMap, positionCoordinateLinear, sideLengthLinear, hRole]

include B in
theorem base_sideLength :
    boundaryRowPart g.val .diagonal 0 = (n : ℝ) := by
  rw [show boundaryRowPart g.val .diagonal 0 = (B.nu.rowLen 0 : ℝ) from B.rowPart_eq .output 0,
    B.dualOutputHeight]

private def orientedCoordinate (r : Role) (k : ℕ) : ℕ :=
  match r with
  | .left | .right => k
  | .output => n - k

private theorem sourceShape_rowLen_le (r : Role) (i : ℕ) :
    (B.sourceShape r).rowLen i ≤ n := by
  have hWidth : (B.sourceShape r).rowLen 0 ≤ n := by
    cases r
    · exact B.dualLeftFits
    · exact B.dualRightFits
    · exact B.dualOutputHeight.le
  exact ((B.sourceShape r).rowLen_anti 0 i (Nat.zero_le _)).trans hWidth

private theorem exists_attachment_of_sourceRow (r : Role) (i : Fin m)
    (hi : 0 < orientedCoordinate (n := n) r ((B.sourceShape r).rowLen i.val)) :
    ∃ a : {a // a ∈ (LatticeDensities.fromLabels h.val).attachmentIndices n},
      a.val.1 = r ∧ rawAttachmentCoordinate a.val = (B.sourceShape r).rowLen i.val := by
  classical
  let k := (B.sourceShape r).rowLen i.val
  let x := orientedCoordinate (n := n) r k
  have hk := B.sourceShape_rowLen_le r i.val
  have hx : x ≤ n := by
    cases r
    · exact hk
    · exact hk
    · exact Nat.sub_le _ _
  have hPos : 0 < x := hi
  let j : Fin n := ⟨x - 1, by omega⟩
  let a : AttachmentIndex n := (r, j)
  have ha : rawAttachmentCoordinate a = k := by
    cases r <;> simp only [a, j, rawAttachmentCoordinate, x, orientedCoordinate] at hPos ⊢ <;> omega
  have hMult : 0 < paddedRowMultiplicity m (B.sourceShape r) k := by
    unfold paddedRowMultiplicity
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hMem : a ∈ (LatticeDensities.fromLabels h.val).attachmentIndices n := by
    rw [LatticeDensities.mem_attachmentIndices, B.attachmentRead_eq_count a, ha]
    exact_mod_cast hMult
  exact ⟨⟨a, hMem⟩, rfl, ha⟩

private theorem boundaryRowPart_eq_boundary (f : Vertex m → ℝ) (d : EdgeOrientation) (i : Fin m) :
    boundaryRowPart f d i.val = match d with
      | .vertical => (boundaryMap f).1 i
      | .horizontal => (boundaryMap f).2.1 i
      | .diagonal => (boundaryMap f).2.2 i := by
  have hi : 0 < i.val + 1 ∧ i.val + 1 ≤ m := ⟨Nat.succ_pos _, Nat.succ_le_of_lt i.isLt⟩
  cases d
  · simp only [boundaryRowPart, leftPart, hi, Nat.add_sub_cancel]
    rw [valueAt_chart f (Nat.zero_le _) hi.2, valueAt_chart f (Nat.zero_le _) i.isLt.le]
    rfl
  · simp only [boundaryRowPart, rightPart, hi, Nat.add_sub_cancel]
    rw [valueAt_chart f hi.2 le_rfl, valueAt_chart f i.isLt.le le_rfl]
    rfl
  · simp only [boundaryRowPart, outputPart, hi, Nat.add_sub_cancel]
    rw [valueAt_chart f le_rfl hi.2, valueAt_chart f le_rfl i.isLt.le]
    rfl

private theorem signed_direction_eq_zero_of_boundary_zero
    (hG : g.val ∈ positiveHiveLabels m) (hRigid : Subsingleton (Fibre (boundary g)))
    (w : activeKernel (hiveConstraint m) g.val) (hW : boundaryMap w.val = 0) :
    w = 0 := by
  have hD : w.val ∈ twoSidedDirections (positiveHiveLabels m) g.val := by
    rw [positiveHiveLabels, twoSidedDirections_halfspaceCone _ hG]
    exact w.property
  obtain ⟨t, ht, hPlus, _⟩ := hD
  have hBoundary : boundaryMap (g.val + t • w.val) = boundary g := by
    change boundaryLinearMap m (g.val + t • w.val) = boundaryLinearMap m g.val
    change boundaryLinearMap m w.val = 0 at hW
    rw [map_add, map_smul, hW, smul_zero, add_zero]
  obtain ⟨h0, hc, _, _⟩ := mem_positiveHiveLabels_iff.mp hPlus
  let g' : Fibre (boundary g) := ⟨⟨g.val + t • w.val, h0, hc⟩, hBoundary⟩
  have hEq := congrArg (fun v : Fibre (boundary g) ↦ v.val.val) (hRigid.elim g' ⟨g, rfl⟩)
  have hwZero : t • w.val = 0 := add_left_cancel (hEq.trans (add_zero g.val).symm)
  exact Subtype.ext ((smul_eq_zero.mp hwZero).resolve_left ht.ne')

/-- The side length and all attachment positions determine every active
direction of a source hive with singleton real boundary fibre. -/
theorem attachmentPositionMap_injective (hm : 0 < m)
    (hG : g.val ∈ positiveHiveLabels m) (hRigid : Subsingleton (Fibre (boundary g))) :
    Function.Injective (B.attachmentPositionMap hm) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro w hw
  have hZero : B.attachmentPositionMap hm w = 0 := LinearMap.mem_ker.mp hw
  have hSize : boundaryRowPart w.val .diagonal 0 = 0 := by
    have he := congrArg Prod.fst hZero
    simpa using he
  have hAll (r : Role) (i : Fin m) : boundaryRowPart w.val (sourceSide r) i.val = 0 := by
    let k := (B.sourceShape r).rowLen i.val
    by_cases hp : 0 < orientedCoordinate (n := n) r k
    · obtain ⟨a, hr, ha⟩ := B.exists_attachment_of_sourceRow r i hp
      have hSpec := B.attachmentRow_spec a
      rw [hr, ha] at hSpec
      have hSame : boundaryRowPart g.val (sourceSide r) i.val =
          boundaryRowPart g.val (sourceSide r) (B.attachmentRow a).val :=
        (B.rowPart_eq r _).trans hSpec.symm
      have hp' := boundaryRowPart_eq_of_activeKernel hG w.property (sourceSide r) hSame
      have hCoord := congrFun (congrArg Prod.snd hZero) a
      rw [attachmentPositionMap_snd, hr] at hCoord
      cases r
      · exact hp'.trans hCoord
      · exact hp'.trans hCoord
      · change boundaryRowPart w.val .diagonal 0 -
          boundaryRowPart w.val .diagonal (B.attachmentRow a).val = 0 at hCoord
        rw [hSize, zero_sub, neg_eq_zero] at hCoord
        exact hp'.trans hCoord
    · have hSpec := B.rowPart_eq r i.val
      cases r with
      | left =>
        have hk : k = 0 := Nat.eq_zero_of_not_pos hp
        change boundaryRowPart g.val .horizontal i.val = (k : ℝ) at hSpec
        rw [hk, Nat.cast_zero] at hSpec
        exact boundaryRowPart_eq_zero_of_activeKernel hG w.property .horizontal hSpec
      | right =>
        have hk : k = 0 := Nat.eq_zero_of_not_pos hp
        change boundaryRowPart g.val .vertical i.val = (k : ℝ) at hSpec
        rw [hk, Nat.cast_zero] at hSpec
        exact boundaryRowPart_eq_zero_of_activeKernel hG w.property .vertical hSpec
      | output =>
        have hk : k = n := by
          have hle : k ≤ n := B.sourceShape_rowLen_le .output i.val
          change ¬ 0 < n - k at hp
          omega
        have hS : boundaryRowPart g.val .diagonal i.val = boundaryRowPart g.val .diagonal 0 := by
          change boundaryRowPart g.val .diagonal i.val = (k : ℝ) at hSpec
          rw [hSpec, hk, B.base_sideLength]
        exact (boundaryRowPart_eq_of_activeKernel hG w.property .diagonal hS).trans hSize
  apply signed_direction_eq_zero_of_boundary_zero hG hRigid w
  apply Prod.ext
  · funext i
    change (boundaryMap w.val).1 i = 0
    have hh := hAll .right i
    simpa only [sourceSide, boundaryRowPart_eq_boundary] using hh
  · apply Prod.ext
    · funext i
      change (boundaryMap w.val).2.1 i = 0
      have hh := hAll .left i
      simpa only [sourceSide, boundaryRowPart_eq_boundary] using hh
    · funext i
      change (boundaryMap w.val).2.2 i = 0
      have hh := hAll .output i
      simpa only [sourceSide, boundaryRowPart_eq_boundary] using hh

end ReflectedBoundaryMatch

end QtSelection.LR.Hive.Measure.Inflation
