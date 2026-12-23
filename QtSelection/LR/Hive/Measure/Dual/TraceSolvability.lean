import QtSelection.LR.Hive.Measure.Dual.AttachmentMoments
import QtSelection.LR.Hive.Measure.Dual.SupportNetwork
import QtSelection.LR.Hive.Measure.SupportedDirections

/-!
# Prescribed attachment coordinates for the support network

A boundary assignment gives one oriented coordinate per actual attachment.
Its canonical extension fixes the omitted corners at oriented coordinate zero.
The boundary pairing of the support network is the signed attachment trace.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone AttachmentRay LatticePresentation
open ReflectedBoundaryMatch (rayRead rayPosition)
open scoped Matrix

variable {n : ℕ}

abbrev ActualAttachment (h : Hive n ℝ) :=
  ↥((LatticeDensities.fromLabels h.val).attachmentIndices n)

/-- Extend the oriented attachment assignment by zero at all unlisted rays. -/
noncomputable def anchoredCoordinate (h : Hive n ℝ) (z : ActualAttachment h → ℝ)
    (r : Role) (k : Fin (n + 1)) : ℝ := by
  classical
  exact if ha : ∃ a : ActualAttachment h, a.val.1 = r ∧ rawAttachmentIndex a.val = k then
    z (Classical.choose ha) else 0

@[simp] theorem anchoredCoordinate_attachment (h : Hive n ℝ)
    (z : ActualAttachment h → ℝ) (a : ActualAttachment h) :
    anchoredCoordinate h z a.val.1 (rawAttachmentIndex a.val) = z a := by
  classical
  let ha : ∃ b : ActualAttachment h, b.val.1 = a.val.1 ∧
      rawAttachmentIndex b.val = rawAttachmentIndex a.val := ⟨a, rfl, rfl⟩
  rw [anchoredCoordinate, dite_eq_left ha]
  exact congrArg z (Subtype.ext (rawAttachmentIndex_inj (Classical.choose_spec ha).1
    (Classical.choose_spec ha).2))

@[simp] theorem anchoredCoordinate_corner (h : Hive n ℝ)
    (z : ActualAttachment h → ℝ) (r : Role) :
    anchoredCoordinate h z r (cornerIndex r) = 0 := by
  classical
  rw [anchoredCoordinate, dite_eq_right]
  rintro ⟨a, ha, hk⟩
  exact rawAttachmentIndex_ne_cornerIndex a.val (hk.trans (congrArg cornerIndex ha).symm)

/-- The raw ray evaluation of prescribed coordinates agrees with the
attachment pairing for all active signed directions. -/
theorem sum_anchored_ray_moments {h : Hive n ℝ} (hH : h.val ∈ positiveHiveLabels n)
    (v : activeKernel (hiveConstraint n) h.val) (z : ActualAttachment h → ℝ) :
    (∑ a, attachmentDirectionMap h v a * z a) =
      ∑ r : Role, ∑ k : Fin (n + 1),
        anchoredCoordinate h z r k * rayRead (LatticeDensities.fromLabels v.val) r k.val := by
  classical
  let D := LatticeDensities.fromLabels v.val
  let A := (LatticeDensities.fromLabels h.val).attachmentIndices n
  let F (a : AttachmentIndex n) :=
    anchoredCoordinate h z a.1 (rawAttachmentIndex a) *
      rayRead D a.1 (rawAttachmentIndex a).val
  have hSingle (a : ↥A) : attachmentDirectionMap h v a * z a = F a.val := by
    have hRead : attachmentDirectionMap h v a = D.attachmentRead a.val := by
      change density v.val a.val.rayIndex = D.attachmentRead a.val
      rw [LatticeDensities.attachmentRead_eq_atIndex, LatticeDensities.fromLabels_atIndex]
    dsimp only [F]
    rw [anchoredCoordinate_attachment, hRead, attachmentRead_eq_rayRead, mul_comm]
  have hAll : (∑ a ∈ A, F a) = ∑ a : AttachmentIndex n, F a := by
    refine Finset.sum_subset (Finset.subset_univ A) ?_
    intro a _ ha
    have hz := inactive_attachment_read_eq_zero hH v a ha
    rw [attachmentRead_eq_rayRead] at hz
    dsimp only [F, D]
    rw [hz, mul_zero]
  have hRole (r : Role) : (∑ i : Fin n, F (r, i)) =
      ∑ k : Fin (n + 1), anchoredCoordinate h z r k * rayRead D r k.val := by
    apply sum_rawAttachmentIndex_eq_sum (f := fun k ↦
      anchoredCoordinate h z r k * rayRead D r k.val) r
    rw [anchoredCoordinate_corner, zero_mul]
  calc
    _ = ∑ a : ↥A, F a.val := Finset.sum_congr rfl fun a _ ↦ hSingle a
    _ = ∑ a ∈ A, F a := Finset.sum_finset_coe F A
    _ = ∑ a : AttachmentIndex n, F a := hAll
    _ = ∑ r : Role, ∑ i : Fin n, F (r, i) := Fintype.sum_prod_type _
    _ = _ := Finset.sum_congr rfl fun r _ ↦ hRole r


private def roleOfDirection : EdgeOrientation → Role
  | .vertical => .right
  | .horizontal => .output
  | .diagonal => .left

/-- The boundary anchors of a position assignment in native chart coordinates. -/
noncomputable def anchoredPosition (h : Hive n ℝ) (s : ℝ)
    (z : ActualAttachment h → ℝ) (a : SupportAnchor n) : ℝ × ℝ :=
  let r := roleOfDirection a.1
  let u := anchoredCoordinate h z r a.2
  rayPosition r s (if r = .output then s - u else u)


@[simp] theorem lineCoordinate_anchoredPosition_right (h : Hive n ℝ) (s : ℝ)
    (z : ActualAttachment h → ℝ) (k : Fin (n + 1)) :
    lineCoordinate .vertical (anchoredPosition h s z (.vertical, k)) =
      anchoredCoordinate h z .right k := rfl

@[simp] theorem lineCoordinate_anchoredPosition_output (h : Hive n ℝ) (s : ℝ)
    (z : ActualAttachment h → ℝ) (k : Fin (n + 1)) :
    lineCoordinate .horizontal (anchoredPosition h s z (.horizontal, k)) =
      s - anchoredCoordinate h z .output k := rfl

@[simp] theorem lineCoordinate_anchoredPosition_left (h : Hive n ℝ) (s : ℝ)
    (z : ActualAttachment h → ℝ) (k : Fin (n + 1)) :
    lineCoordinate .diagonal (anchoredPosition h s z (.diagonal, k)) =
      anchoredCoordinate h z .left k := by
  simp [lineCoordinate, anchoredPosition, roleOfDirection, rayPosition]

/-- The coordinate vector for the prescribed boundary positions. -/
noncomputable def anchoredAssignment (h : Hive n ℝ) (s : ℝ)
    (z : ActualAttachment h → ℝ) (p : SupportAnchor n × Fin 2) : ℝ :=
  if p.2 = 0 then (anchoredPosition h s z p.1).1 else (anchoredPosition h s z p.1).2

@[simp] theorem positionAt_anchoredAssignment (h : Hive n ℝ) (s : ℝ)
    (z : ActualAttachment h → ℝ) (x : Vertex n × Fin 2 → ℝ) (a : SupportAnchor n) :
    PositionNetwork.positionAt x (anchoredAssignment h s z) (.inr a) =
      anchoredPosition h s z a := by
  simp [PositionNetwork.positionAt, anchoredAssignment]

private theorem signedLineCoordinate_anchoredPosition (h : Hive n ℝ)
    (s : ℝ) (z : ActualAttachment h → ℝ) (a : SupportAnchor n) :
    PositionNetwork.signedLineCoordinate a.1 (anchoredPosition h s z a) =
      anchoredCoordinate h z (roleOfDirection a.1) a.2 -
        if a.1 = .horizontal then s else 0 := by
  obtain ⟨d,k⟩ := a
  cases d <;>
    simp [anchoredPosition, roleOfDirection, rayPosition, PositionNetwork.signedLineCoordinate,
      lineCoordinate]

private theorem boundaryMatrix_apply (H : PositiveLatticeMeasure n)
    (b : SupportAnchor n × Fin 2 → ℝ) (e : SupportNetworkEdge H) :
    ((supportNetwork H).boundaryMatrix *ᵥ b) e =
      match e with
      | .inl _ => 0
      | .inr a => -PositionNetwork.signedLineCoordinate a.val.1
          (PositionNetwork.positionAt (0 : Vertex n × Fin 2 → ℝ) b (.inr a.val)) := by
  have he := (supportNetwork H).mulVec_add_apply_eq_signedLineCoordinates
    (0 : Vertex n × Fin 2 → ℝ) b e
  have h0 (d : EdgeOrientation) :
      PositionNetwork.signedLineCoordinate d (0, 0) = 0 := by
    cases d <;> simp [PositionNetwork.signedLineCoordinate, lineCoordinate]
  cases e <;>
    simpa [supportNetwork, PositionNetwork.positionAt, h0,
      Matrix.mulVec_zero] using he

private theorem multiplierDensities_exitArray_of_absent (H : PositiveLatticeMeasure n)
    (m : SupportNetworkEdge H → ℝ) (a : SupportAnchor n)
    (ha : PlanarPresentation.exitArray H.val a.1 a.2.val = 0) :
    PlanarPresentation.exitArray (multiplierDensities H m) a.1 a.2.val = 0 := by
  obtain ⟨d, k⟩ := a
  have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  have hZero (i : DensityIndex n) (hi : H.val.atIndex i = 0) :
      (multiplierDensities H m).atIndex i = 0 := by
    by_contra hne
    exact (multiplierDensities_support H m hne) hi
  cases d with
  | vertical => exact hZero (.rayRight _ hk) ha
  | horizontal => exact hZero (.rayDiagonal _ hk) ha
  | diagonal => exact hZero (.rayLeft _ hk) ha

private theorem sum_present_rays_eq_sum (H : PositiveLatticeMeasure n)
    (m : SupportNetworkEdge H → ℝ) (f : SupportAnchor n → ℝ) :
    (∑ a : RaySupportEdge H, m (.inr a) * f a.val) =
      ∑ a : SupportAnchor n, PlanarPresentation.exitArray (multiplierDensities H m)
        a.1 a.2.val * f a := by
  classical
  let F (a : SupportAnchor n) :=
    PlanarPresentation.exitArray (multiplierDensities H m) a.1 a.2.val * f a
  calc
    _ = ∑ a : RaySupportEdge H, F a.val := by
      apply Finset.sum_congr rfl
      intro a _
      dsimp only [F]
      rw [multiplierDensities_exitArray_of_present]
    _ = ∑ a : SupportAnchor n, F a := by
      let P (a : SupportAnchor n) := PlanarPresentation.exitArray H.val a.1 a.2.val ≠ 0
      have hUniverse : (Finset.univ : Finset (RaySupportEdge H)) =
          (Finset.univ : Finset (SupportAnchor n)).subtype P := by
        ext a
        simp
      rw [hUniverse, Finset.sum_subtype_eq_sum_filter]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a ha hNot
      have hp : ¬ P a := fun hp ↦ hNot (Finset.mem_filter.mpr ⟨ha, hp⟩)
      dsimp only [F]
      rw [multiplierDensities_exitArray_of_absent H m a (Classical.not_not.mp hp), zero_mul]

private theorem weight_eq_sum_diagonalExit (D : LatticeDensities ℝ) (hs : D.Supported n) :
    D.weight n = ∑ k : Fin (n + 1), D.diagonalExit k.val := by
  rw [Fin.sum_univ_succ, LatticeDensities.weight]
  change _ = D.diagonalExit 0 + ∑ k : Fin n, D.diagonalExit (k.val + 1)
  rw [hs.diagonalExit_origin, zero_add,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ D.diagonalExit (j + 1))]

private theorem anchoredAssignment_boundary_pairing {h : Hive n ℝ}
    (H : PositiveLatticeMeasure n) (s : ℝ) (z : ActualAttachment h → ℝ)
    (m : SupportNetworkEdge H → ℝ) :
    m ⬝ᵥ ((supportNetwork H).boundaryMatrix *ᵥ anchoredAssignment h s z) =
      (multiplierDensities H m).weight n * s -
        ∑ r : Role, ∑ k : Fin (n + 1),
          anchoredCoordinate h z r k * rayRead (multiplierDensities H m) r k.val := by
  let D := multiplierDensities H m
  let f (a : SupportAnchor n) := -PositionNetwork.signedLineCoordinate a.1
    (anchoredPosition h s z a)
  calc
    _ = ∑ a : RaySupportEdge H, m (.inr a) * f a.val := by
      rw [dotProduct, Fintype.sum_sum_type]
      simp [boundaryMatrix_apply, f]
    _ = ∑ a : SupportAnchor n, PlanarPresentation.exitArray D a.1 a.2.val * f a :=
      sum_present_rays_eq_sum H m f
    _ = _ := by
      rw [Fintype.sum_prod_type, weight_eq_sum_diagonalExit D
        (multiplierDensities_supported H m)]
      change (∑ d ∈ ({EdgeOrientation.vertical, .horizontal, .diagonal} :
        Finset EdgeOrientation), ∑ k : Fin (n + 1),
          PlanarPresentation.exitArray D d k.val * f (d, k)) =
        (∑ k : Fin (n + 1), D.diagonalExit k.val) * s -
          ∑ r ∈ Role.all, ∑ k : Fin (n + 1), anchoredCoordinate h z r k * rayRead D r k.val
      simp [f, signedLineCoordinate_anchoredPosition, PlanarPresentation.exitArray,
        roleOfDirection, Role.all, rayRead, mul_comm, Finset.sum_neg_distrib]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      ring

/-- The signed attachment trace equations characterize solvability of the
line-coordinate equations on the support with these prescribed anchors. -/
theorem exists_support_placement_iff_trace {h : Hive n ℝ} (hH : h.val ∈ positiveHiveLabels n)
    (s : ℝ) (z : ActualAttachment h → ℝ) :
    let N := supportNetwork (positiveLabelsEquivLatticeMeasures n ⟨h.val, hH⟩)
    (∃ x, N.freeMatrix *ᵥ x + N.boundaryMatrix *ᵥ anchoredAssignment h s z = 0) ↔
      ∀ v : activeKernel (hiveConstraint n) h.val,
        (∑ a, attachmentDirectionMap h v a * z a) =
          (LatticeDensities.fromLabels v.val).weight n * s := by
  let f : positiveHiveLabels n := ⟨h.val, hH⟩
  let H := positiveLabelsEquivLatticeMeasures n f
  let N := supportNetwork H
  change (∃ x, N.freeMatrix *ᵥ x + N.boundaryMatrix *ᵥ anchoredAssignment h s z = 0) ↔ _
  rw [PositionNetwork.exists_mulVec_add_eq_zero_iff]
  constructor
  · intro hSol v
    let D := LatticeDensities.fromLabels v.val
    let m := readSupportMultipliers H D
    have hSub : Function.support (D.atIndex : DensityIndex n → ℝ) ⊆ H.support := by
      rw [support_positiveLabelsEquivLatticeMeasures]
      intro i hi hz
      apply hi
      rw [LatticeDensities.fromLabels_atIndex]
      exact density_eq_zero_of_activeKernel hH v.property i hz
    have hD : multiplierDensities H m = D :=
      multiplierDensities_readSupportMultipliers H D (LatticeDensities.supported_fromLabels _) hSub
    have hBal : m ᵥ* N.freeMatrix = 0 := by
      change m ᵥ* (supportNetwork H).freeMatrix = 0
      rw [vecMul_supportNetwork_freeMatrix_eq_zero_iff, hD]
      exact LatticeDensities.balanced_fromLabels _
    have hz := hSol m hBal
    change m ⬝ᵥ ((supportNetwork H).boundaryMatrix *ᵥ anchoredAssignment h s z) = 0 at hz
    rw [anchoredAssignment_boundary_pairing, hD, sub_eq_zero] at hz
    exact (sum_anchored_ray_moments hH v z).trans hz.symm
  · intro hTrace m hm
    let D := multiplierDensities H m
    have hBal := (vecMul_supportNetwork_freeMatrix_eq_zero_iff H m).mp hm
    obtain ⟨v, hv⟩ := exists_activeDirection_of_signedSupported f D
      (multiplierDensities_supported H m) hBal (by
        intro i hi
        by_contra hne
        have hmem := multiplierDensities_support H m hne
        rw [support_positiveLabelsEquivLatticeMeasures] at hmem
        exact hmem hi)
    change m ⬝ᵥ ((supportNetwork H).boundaryMatrix *ᵥ anchoredAssignment h s z) = 0
    rw [anchoredAssignment_boundary_pairing]
    change D.weight n * s - (∑ r : Role, ∑ k : Fin (n + 1),
      anchoredCoordinate h z r k * rayRead D r k.val) = 0
    rw [← hv, ← sum_anchored_ray_moments hH v z, hTrace v, sub_self]


/-- A signed trace assignment extends to a chart placement preserving each
bounded edge line and the prescribed native outward ray lines. -/
theorem exists_native_support_placement_of_trace {h : Hive n ℝ}
    (hH : h.val ∈ positiveHiveLabels n) (s : ℝ) (z : ActualAttachment h → ℝ)
    (hTrace : ∀ v : activeKernel (hiveConstraint n) h.val,
      (∑ a, attachmentDirectionMap h v a * z a) =
        (LatticeDensities.fromLabels v.val).weight n * s) :
    ∃ x : Vertex n → ℝ × ℝ,
      (∀ e : Edge n, edgeWeight (LatticeDensities.fromLabels h.val) e ≠ 0 →
        lineCoordinate e.val.1 (x (edgeSource e)) =
          lineCoordinate e.val.1 (x (edgeTarget e))) ∧
      (∀ (d : EdgeOrientation) (k : Fin (n + 1)),
        PlanarPresentation.exitArray (LatticeDensities.fromLabels h.val) d k.val ≠ 0 →
        lineCoordinate d (x (rayVertex d k)) =
          lineCoordinate d (anchoredPosition h s z (d, k))) := by
  let H := positiveLabelsEquivLatticeMeasures n ⟨h.val, hH⟩
  have hSol := (exists_support_placement_iff_trace hH s z).mpr hTrace
  obtain ⟨x, hx⟩ := hSol
  have heq := ((supportNetwork H).matrix_eq_zero_iff_lineCoordinates x
    (anchoredAssignment h s z)).mp hx
  refine ⟨fun p ↦ (x (p, 0), x (p, 1)), ?_, ?_⟩
  · intro e he
    simpa only [supportNetwork, PositionNetwork.positionAt] using
      heq (.inl (⟨e, he⟩ : BoundedSupportEdge H))
  · intro d k hk
    have ha := heq (.inr (⟨(d, k), hk⟩ : RaySupportEdge H))
    change lineCoordinate d (x (rayVertex d k, 0), x (rayVertex d k, 1)) =
      lineCoordinate d (PositionNetwork.positionAt x (anchoredAssignment h s z) (.inr (d, k)))
      at ha
    simpa only [positionAt_anchoredAssignment] using ha

end QtSelection.LR.Hive.Measure.Inflation
