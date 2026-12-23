import QtSelection.LR.Hive.Measure.Dual.TracePlacement

/-!
# Attachment pairings and signed boundary moments

The outward ray terms of a moved reflected lattice measure are naturally
indexed by its raw exit arrays. Omitting the zero-oriented-coordinate
corners and the inactive rays gives exactly its attachment pairing.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone
open ReflectedBoundaryMatch (rayRead)

variable {m n : ℕ} {g : Hive m ℝ} {h : Hive n ℝ}

/-- A moved coordinate in the orientation used by the trace identity. -/
def orientedRayCoordinate (x : Vertex n → ℝ × ℝ) (s : ℝ)
    (r : Role) (k : Fin (n + 1)) : ℝ :=
  match r with
  | .left => (x (Vertex.left n k)).2
  | .right => (x (Vertex.right n k)).1
  | .output => s - (x (Vertex.diagonal n k)).1

/-- The oriented contribution of a source row to its reflected position. -/
def sourceOrientedRow (f : Vertex m → ℝ) (r : Role) (i : ℕ) : ℝ :=
  match r with
  | .left => boundaryRowPart f .horizontal i
  | .right => boundaryRowPart f .vertical i
  | .output => boundaryRowPart f .diagonal 0 - boundaryRowPart f .diagonal i

private def rawAttachmentIndex (a : AttachmentIndex n) : Fin (n + 1) :=
  match a.1 with
  | .left | .right => a.2.succ
  | .output => a.2.succ.rev

private theorem rawAttachmentIndex_val (a : AttachmentIndex n) :
    (rawAttachmentIndex a).val = rawAttachmentCoordinate a := by
  rcases a with ⟨r, i⟩
  cases r <;> simp [rawAttachmentIndex, rawAttachmentCoordinate, Fin.val_rev]

private theorem attachmentRead_eq_rayRead (D : LatticeDensities ℝ) (a : AttachmentIndex n) :
    D.attachmentRead a = rayRead D a.1 (rawAttachmentIndex a).val := by
  rw [rawAttachmentIndex_val]
  rcases a with ⟨r, i⟩
  cases r <;> rfl

private theorem inactive_attachment_read_eq_zero (hh : h.val ∈ positiveHiveLabels n)
    (v : activeKernel (hiveConstraint n) h.val) (a : AttachmentIndex n)
    (ha : a ∉ (LatticeDensities.fromLabels h.val).attachmentIndices n) :
    (LatticeDensities.fromLabels v.val).attachmentRead a = 0 := by
  have hLe : (LatticeDensities.fromLabels h.val).attachmentRead a ≤ 0 :=
    le_of_not_gt (fun hp ↦ ha ((LatticeDensities.mem_attachmentIndices _ _).mpr hp))
  rw [LatticeDensities.attachmentRead_eq_atIndex, LatticeDensities.fromLabels_atIndex] at hLe ⊢
  exact density_eq_zero_of_activeKernel hh v.property _
    (le_antisymm hLe (density_nonnegative hh a.rayIndex))

private def movedRayMoment (D : LatticeDensities ℝ) (x : Vertex n → ℝ × ℝ) (s : ℝ)
    (r : Role) (k : Fin (n + 1)) : ℝ :=
  orientedRayCoordinate x s r k * rayRead D r k.val

private def cornerIndex (r : Role) : Fin (n + 1) :=
  match r with
  | .left | .right => 0
  | .output => Fin.last n

namespace ReflectedBoundaryMatch

variable (B : ReflectedBoundaryMatch g h)

private theorem omitted_movedRayMoment_eq_zero (hG : g.val ∈ positiveHiveLabels m)
    (hH : h.val ∈ positiveHiveLabels n) (w : activeKernel (hiveConstraint m) g.val)
    (v : activeKernel (hiveConstraint n) h.val) (x : Vertex n → ℝ × ℝ)
    (hRow : ∀ (r : Role) (k : Fin (n + 1)) (i : Fin m),
      (B.sourceShape r).rowLen i.val = k.val →
      orientedRayCoordinate x (boundaryRowPart w.val .diagonal 0) r k = sourceOrientedRow w.val r i.val)
    (r : Role) :
    movedRayMoment (LatticeDensities.fromLabels v.val) x (boundaryRowPart w.val .diagonal 0)
      r (cornerIndex r) = 0 := by
  unfold movedRayMoment
  by_cases hr : rayRead (LatticeDensities.fromLabels v.val) r (cornerIndex (n := n) r).val = 0
  · rw [hr, mul_zero]
  · obtain ⟨i, hi⟩ := B.exists_sourceRow_of_ray_pos
      (rayRead_base_pos_of_active_ne_zero hH v r (cornerIndex r) hr)
    have hp := B.rowPart_eq r i.val
    rw [hi] at hp
    rw [hRow r (cornerIndex r) i hi]
    cases r with
    | left =>
      have hp' : boundaryRowPart g.val .horizontal i.val = 0 := by
        simpa [cornerIndex, sourceSide] using hp
      have hw := boundaryRowPart_eq_zero_of_activeKernel hG w.property .horizontal hp'
      simp [sourceOrientedRow, hw]
    | right =>
      have hp' : boundaryRowPart g.val .vertical i.val = 0 := by
        simpa [cornerIndex, sourceSide] using hp
      have hw := boundaryRowPart_eq_zero_of_activeKernel hG w.property .vertical hp'
      simp [sourceOrientedRow, hw]
    | output =>
      have hp' : boundaryRowPart g.val .diagonal i.val = (n : ℝ) := by
        simpa [cornerIndex, sourceSide] using hp
      have hw := boundaryRowPart_eq_of_activeKernel hG w.property .diagonal
        (hp'.trans B.base_sideLength.symm)
      simp [sourceOrientedRow, hw]

private theorem sum_rawAttachmentIndex_eq_sum {f : Fin (n + 1) → ℝ} (r : Role)
    (hz : f (cornerIndex r) = 0) :
    (∑ i : Fin n, f (rawAttachmentIndex (r, i))) = ∑ k : Fin (n + 1), f k := by
  cases r with
  | left | right =>
    rw [Fin.sum_univ_succ]
    have h0 : f 0 = 0 := by simpa [cornerIndex] using hz
    simp [rawAttachmentIndex, h0]
  | output =>
    have hr : (∑ k : Fin (n + 1), f k.rev) = ∑ k : Fin (n + 1), f k :=
      Equiv.sum_comp Fin.revPerm f
    rw [← hr, Fin.sum_univ_succ]
    have hlast : f (Fin.last n) = 0 := hz
    simp [rawAttachmentIndex, hlast]

/-- The attachment pairing is exactly the moved trace moment in the three
native exit arrays when each contributing source row gives its ray position. -/
theorem attachment_moments_eq (hm : 0 < m) (hG : g.val ∈ positiveHiveLabels m)
    (hH : h.val ∈ positiveHiveLabels n) (w : activeKernel (hiveConstraint m) g.val)
    (v : activeKernel (hiveConstraint n) h.val) (x : Vertex n → ℝ × ℝ)
    (hRow : ∀ (r : Role) (k : Fin (n + 1)) (i : Fin m),
      (B.sourceShape r).rowLen i.val = k.val →
      orientedRayCoordinate x (boundaryRowPart w.val .diagonal 0) r k = sourceOrientedRow w.val r i.val) :
    (∑ a, attachmentDirectionMap h v a * (B.attachmentPositionMap hm w).2 a) =
      (∑ k : Fin (n + 1), (x (Vertex.right n k)).1 * rightRay v.val k.val) +
      (∑ k : Fin (n + 1), ((B.attachmentPositionMap hm w).1 - (x (Vertex.diagonal n k)).1) *
        diagonalRay v.val k.val) +
      (∑ k : Fin (n + 1), (x (Vertex.left n k)).2 * leftRay v.val k.val) := by
  classical
  let D := LatticeDensities.fromLabels v.val
  let s := boundaryRowPart w.val .diagonal 0
  let A := (LatticeDensities.fromLabels h.val).attachmentIndices n
  let f (a : AttachmentIndex n) := movedRayMoment D x s a.1 (rawAttachmentIndex a)
  have hSingle (a : ↥A) :
      attachmentDirectionMap h v a * (B.attachmentPositionMap hm w).2 a = f a.val := by
    have hRowLen := B.attachmentRow_spec a
    rw [B.rowPart_eq, ← rawAttachmentIndex_val] at hRowLen
    have hIndex : (B.sourceShape a.val.1).rowLen (B.attachmentRow a).val =
        (rawAttachmentIndex a.val).val := by exact_mod_cast hRowLen
    have hAt := hRow a.val.1 (rawAttachmentIndex a.val) (B.attachmentRow a) hIndex
    have hDir : attachmentDirectionMap h v a = D.attachmentRead a.val := by
      change density v.val a.val.rayIndex = (LatticeDensities.fromLabels v.val).attachmentRead a.val
      rw [LatticeDensities.attachmentRead_eq_atIndex, LatticeDensities.fromLabels_atIndex]
    have hPos : (B.attachmentPositionMap hm w).2 a = sourceOrientedRow w.val a.val.1
        (B.attachmentRow a).val := B.attachmentPositionMap_snd hm w a
    change _ = orientedRayCoordinate x s a.val.1 (rawAttachmentIndex a.val) *
      rayRead D a.val.1 (rawAttachmentIndex a.val).val
    rw [hDir, hPos, attachmentRead_eq_rayRead, hAt, mul_comm]
  have hAll : (∑ a ∈ A, f a) = ∑ a : AttachmentIndex n, f a := by
    apply Finset.sum_subset (Finset.subset_univ A)
    intro a _ ha
    have hZero := inactive_attachment_read_eq_zero hH v a ha
    rw [attachmentRead_eq_rayRead] at hZero
    change orientedRayCoordinate x s a.1 (rawAttachmentIndex a) *
      rayRead (LatticeDensities.fromLabels v.val) a.1 (rawAttachmentIndex a).val = 0
    rw [hZero, mul_zero]
  have hRole (r : Role) : (∑ i : Fin n, f (r, i)) = ∑ k : Fin (n + 1), movedRayMoment D x s r k :=
    sum_rawAttachmentIndex_eq_sum r (B.omitted_movedRayMoment_eq_zero hG hH w v x hRow r)
  calc
    _ = ∑ a : ↥A, f a.val := Finset.sum_congr rfl fun a _ ↦ hSingle a
    _ = ∑ a ∈ A, f a := Finset.sum_finset_coe f A
    _ = ∑ a : AttachmentIndex n, f a := hAll
    _ = ∑ r : Role, ∑ i : Fin n, f (r, i) := Fintype.sum_prod_type _
    _ = ∑ r : Role, ∑ k : Fin (n + 1), movedRayMoment D x s r k :=
      Finset.sum_congr rfl fun r _ ↦ hRole r
    _ = _ := by
      change (∑ r ∈ Role.all, ∑ k : Fin (n + 1), movedRayMoment D x s r k) = _
      rw [B.attachmentPositionMap_fst]
      simp [Role.all, movedRayMoment, orientedRayCoordinate, rayRead, D, s,
        LatticeDensities.fromLabels]
      ring


end ReflectedBoundaryMatch


namespace AttachmentRay

/-- Read an attachment in the native array for its outward ray. -/
abbrev rawAttachmentIndex (a : AttachmentIndex n) :=
  Inflation.rawAttachmentIndex a

theorem rawAttachmentIndex_val (a : AttachmentIndex n) :
    (rawAttachmentIndex a).val = rawAttachmentCoordinate a :=
  Inflation.rawAttachmentIndex_val a

theorem attachmentRead_eq_rayRead (D : LatticeDensities ℝ) (a : AttachmentIndex n) :
    D.attachmentRead a = rayRead D a.1 (rawAttachmentIndex a).val :=
  Inflation.attachmentRead_eq_rayRead D a

theorem inactive_attachment_read_eq_zero (hh : h.val ∈ positiveHiveLabels n)
    (v : activeKernel (hiveConstraint n) h.val) (a : AttachmentIndex n)
    (ha : a ∉ (LatticeDensities.fromLabels h.val).attachmentIndices n) :
    (LatticeDensities.fromLabels v.val).attachmentRead a = 0 :=
  Inflation.inactive_attachment_read_eq_zero hh v a ha

/-- The raw corner index omitted when listing attachments for a role. -/
abbrev cornerIndex (r : Role) : Fin (n + 1) :=
  Inflation.cornerIndex r

theorem sum_rawAttachmentIndex_eq_sum {f : Fin (n + 1) → ℝ} (r : Role)
    (hz : f (cornerIndex r) = 0) :
    (∑ i : Fin n, f (rawAttachmentIndex (r, i))) = ∑ k : Fin (n + 1), f k :=
  ReflectedBoundaryMatch.sum_rawAttachmentIndex_eq_sum r hz

@[simp] theorem cornerIndex_left : cornerIndex (n := n) .left = 0 := rfl

@[simp] theorem cornerIndex_right : cornerIndex (n := n) .right = 0 := rfl

@[simp] theorem cornerIndex_output : cornerIndex (n := n) .output = Fin.last n := rfl

theorem rawAttachmentIndex_inj {a b : AttachmentIndex n}
    (hr : a.1 = b.1) (hk : rawAttachmentIndex a = rawAttachmentIndex b) : a = b := by
  obtain ⟨r, i⟩ := a
  obtain ⟨q, j⟩ := b
  change r = q at hr
  subst q
  congr 1
  cases r with
  | left | right => exact Fin.succ_inj.mp hk
  | output => exact Fin.succ_inj.mp (Fin.rev_injective hk)

theorem rawAttachmentIndex_ne_cornerIndex (a : AttachmentIndex n) :
    rawAttachmentIndex a ≠ cornerIndex a.1 := by
  obtain ⟨r, i⟩ := a
  cases r with
  | left | right => exact Fin.succ_ne_zero i
  | output =>
    intro h
    change i.succ.rev = Fin.last n at h
    exact Fin.succ_ne_zero i (Fin.rev_injective (h.trans (Fin.rev_zero n).symm))

end AttachmentRay

end QtSelection.LR.Hive.Measure.Inflation
