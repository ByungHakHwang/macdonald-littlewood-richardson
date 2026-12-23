import QtSelection.LR.Hive.Measure.Planar.PositionConstraints
import QtSelection.LR.Hive.Measure.Planar.LatticePresentation
import QtSelection.LR.Hive.Measure.Extremal

/-!
# Position constraints on the support of a native lattice measure

The free nodes are all lattice vertices. Each present bounded edge is a
network edge and each present outward ray goes to its own fixed node.
Extending network multipliers by zero gives precisely the signed lattice
densities on this support. The free transpose equations are their balance
equations.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation LatticePresentation
open scoped Matrix

variable {n : ℕ}

/-- A fixed node for one of the possible outward boundary rays. -/
abbrev SupportAnchor (n : ℕ) := EdgeOrientation × Fin (n + 1)

abbrev BoundedSupportEdge (H : PositiveLatticeMeasure n) :=
  {e : Edge n // edgeWeight H.val e ≠ 0}

abbrev RaySupportEdge (H : PositiveLatticeMeasure n) :=
  {a : SupportAnchor n // PlanarPresentation.exitArray H.val a.1 a.2.val ≠ 0}

noncomputable instance (H : PositiveLatticeMeasure n) : Fintype (BoundedSupportEdge H) :=
  Fintype.ofFinite _

noncomputable instance (H : PositiveLatticeMeasure n) : Fintype (RaySupportEdge H) :=
  Fintype.ofFinite _

/-- The nonzero native bounded edges and outward rays. -/
abbrev SupportNetworkEdge (H : PositiveLatticeMeasure n) :=
  BoundedSupportEdge H ⊕ RaySupportEdge H

/-- The support graph, with one fixed endpoint at the end of each ray. -/
def supportNetwork (H : PositiveLatticeMeasure n) :
    PositionNetwork (Vertex n) (SupportAnchor n) (SupportNetworkEdge H) where
  source
    | .inl e => .inl (edgeSource e.val)
    | .inr a => .inl (rayVertex a.val.1 a.val.2)
  target
    | .inl e => .inl (edgeTarget e.val)
    | .inr a => .inr a.val
  direction
    | .inl e => e.val.val.1
    | .inr a => a.val.1

private def edgeAt (d : EdgeOrientation) (j i : ℕ) (h : valid n d j i) : Edge n :=
  ⟨(d, Vertex.chart n j i (LatticePresentation.valid_low h).1 (LatticePresentation.valid_low h).2), h⟩

private noncomputable def boundedMultiplier (H : PositiveLatticeMeasure n)
    (m : SupportNetworkEdge H → ℝ) (e : Edge n) : ℝ :=
  if h : edgeWeight H.val e ≠ 0 then m (.inl ⟨e, h⟩) else 0

private noncomputable def rayMultiplier (H : PositiveLatticeMeasure n)
    (m : SupportNetworkEdge H → ℝ) (a : SupportAnchor n) : ℝ :=
  if h : PlanarPresentation.exitArray H.val a.1 a.2.val ≠ 0 then m (.inr ⟨a, h⟩) else 0

private noncomputable def boundedMultiplierAt (H : PositiveLatticeMeasure n)
    (m : SupportNetworkEdge H → ℝ) (d : EdgeOrientation) (j i : ℕ) : ℝ :=
  if h : valid n d j i then boundedMultiplier H m (edgeAt d j i h) else 0

private noncomputable def rayMultiplierAt (H : PositiveLatticeMeasure n)
    (m : SupportNetworkEdge H → ℝ) (d : EdgeOrientation) (k : ℕ) : ℝ :=
  if h : k ≤ n then rayMultiplier H m (d, ⟨k, Nat.lt_succ_of_le h⟩) else 0

/-- Convert edge multipliers to signed lattice densities, filling absent entries by zero. -/
noncomputable def multiplierDensities (H : PositiveLatticeMeasure n)
    (m : SupportNetworkEdge H → ℝ) : LatticeDensities ℝ where
  vertical := boundedMultiplierAt H m .vertical
  horizontal := boundedMultiplierAt H m .horizontal
  diagonal := boundedMultiplierAt H m .diagonal
  leftExit := rayMultiplierAt H m .diagonal
  rightExit := rayMultiplierAt H m .vertical
  diagonalExit := rayMultiplierAt H m .horizontal

theorem multiplierDensities_supported (H : PositiveLatticeMeasure n)
    (m : SupportNetworkEdge H → ℝ) : (multiplierDensities H m).Supported n where
  vertical_zero j i h := by simp [multiplierDensities, boundedMultiplierAt, valid, h]
  horizontal_zero j i h := by simp [multiplierDensities, boundedMultiplierAt, valid, h]
  diagonal_zero j i h := by simp [multiplierDensities, boundedMultiplierAt, valid, h]
  leftExit_zero k h := by simp [multiplierDensities, rayMultiplierAt, Nat.not_le_of_lt h]
  rightExit_zero k h := by simp [multiplierDensities, rayMultiplierAt, Nat.not_le_of_lt h]
  diagonalExit_zero k h := by simp [multiplierDensities, rayMultiplierAt, Nat.not_le_of_lt h]
  diagonalExit_origin := by
    simp [multiplierDensities, rayMultiplierAt, rayMultiplier, PlanarPresentation.exitArray,
      H.property.1.diagonalExit_origin]

private theorem edgeDensity_multiplierDensities (H : PositiveLatticeMeasure n)
    (m : SupportNetworkEdge H → ℝ) (d : EdgeOrientation) (j i : ℕ) :
    edgeDensity (multiplierDensities H m) d j i = boundedMultiplierAt H m d j i := by
  cases d <;> rfl

private theorem edgeWeight_multiplierDensities (H : PositiveLatticeMeasure n)
    (m : SupportNetworkEdge H → ℝ) (e : Edge n) :
    edgeWeight (multiplierDensities H m) e = boundedMultiplier H m e := by
  rcases e with ⟨⟨d, p⟩, he⟩
  change edgeDensity (multiplierDensities H m) d p.val.1.val p.val.2.val = _
  rw [edgeDensity_multiplierDensities, boundedMultiplierAt, dite_eq_left he]
  apply congrArg (boundedMultiplier H m)
  apply Subtype.ext
  refine Prod.ext rfl ?_
  exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))

private theorem exitArray_multiplierDensities (H : PositiveLatticeMeasure n)
    (m : SupportNetworkEdge H → ℝ) (a : SupportAnchor n) :
    PlanarPresentation.exitArray (multiplierDensities H m) a.1 a.2.val = rayMultiplier H m a := by
  rcases a with ⟨d, k⟩
  have hk := Nat.le_of_lt_succ k.isLt
  have hd : PlanarPresentation.exitArray (multiplierDensities H m) d k.val =
      rayMultiplierAt H m d k.val := by cases d <;> rfl
  rw [hd, rayMultiplierAt, dite_eq_left hk]

private theorem sum_subtype_extend_by_zero {A : Type*} [Fintype A] {P : A → Prop}
    [Fintype {a // P a}] (f : A → ℝ) (hz : ∀ a, ¬ P a → f a = 0) :
    (∑ a : {a // P a}, f a.val) = ∑ a, f a := by
  classical
  have hUniverse : (Finset.univ : Finset {a // P a}) = (Finset.univ : Finset A).subtype P := by
    ext a
    simp
  rw [hUniverse, Finset.sum_subtype_eq_sum_filter]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a ha hNot
  exact hz a (fun hp ↦ hNot (Finset.mem_filter.mpr ⟨ha, hp⟩))

private theorem sum_boundedMultiplier (H : PositiveLatticeMeasure n)
    (m : SupportNetworkEdge H → ℝ) (site : Edge n → Vertex n) (d : EdgeOrientation)
    (p : Vertex n) :
    open Classical in
    (∑ e : BoundedSupportEdge H, if e.val.val.1 = d ∧ site e.val = p then m (.inl e) else 0) =
      ∑ e : Edge n, if e.val.1 = d ∧ site e = p
        then edgeWeight (multiplierDensities H m) e else 0 := by
  classical
  calc
    _ = ∑ e : BoundedSupportEdge H, if e.val.val.1 = d ∧ site e.val = p
        then edgeWeight (multiplierDensities H m) e.val else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      simp [edgeWeight_multiplierDensities, boundedMultiplier, e.property]
    _ = _ := by
      refine sum_subtype_extend_by_zero (P := fun e : Edge n ↦ edgeWeight H.val e ≠ 0)
        (fun e ↦ if e.val.1 = d ∧ site e = p
          then edgeWeight (multiplierDensities H m) e else 0) ?_
      intro e hNot
      have hz : edgeWeight H.val e = 0 := Classical.not_not.mp hNot
      simp [edgeWeight_multiplierDensities, boundedMultiplier, hz]

private theorem sum_rayMultiplier (H : PositiveLatticeMeasure n)
    (m : SupportNetworkEdge H → ℝ) (d : EdgeOrientation) (p : Vertex n) :
    open Classical in
    (∑ a : RaySupportEdge H, if a.val.1 = d ∧ rayVertex a.val.1 a.val.2 = p
      then m (.inr a) else 0) = outwardRay (multiplierDensities H m) d p := by
  classical
  let D := multiplierDensities H m
  calc
    _ = ∑ a : RaySupportEdge H, if a.val.1 = d ∧ rayVertex a.val.1 a.val.2 = p
        then PlanarPresentation.exitArray D a.val.1 a.val.2.val else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      simp [D, exitArray_multiplierDensities, rayMultiplier, a.property]
    _ = ∑ a : SupportAnchor n, if a.1 = d ∧ rayVertex a.1 a.2 = p
        then PlanarPresentation.exitArray D a.1 a.2.val else 0 := by
      refine sum_subtype_extend_by_zero
        (P := fun a : SupportAnchor n ↦ PlanarPresentation.exitArray H.val a.1 a.2.val ≠ 0)
        (fun a ↦ if a.1 = d ∧ rayVertex a.1 a.2 = p
          then PlanarPresentation.exitArray D a.1 a.2.val else 0) ?_
      intro a hNot
      have hz : PlanarPresentation.exitArray H.val a.1 a.2.val = 0 := Classical.not_not.mp hNot
      simp [D, exitArray_multiplierDensities, rayMultiplier, hz]
    _ = ∑ k : Fin (n + 1), if rayVertex d k = p then PlanarPresentation.exitArray D d k.val else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single d]
      · simp
      · intro e _ he
        simp [he]
      · simp
    _ = _ := by
      simpa [ite_mul] using (sum_weighted_outwardRay D d (fun q ↦ if q = p then 1 else 0)).symm

/-- Multiplier flux at each free node is exactly the flux of the signed native data. -/
theorem multiplierFlux_supportNetwork_eq_nativeFlux (H : PositiveLatticeMeasure n)
    (m : SupportNetworkEdge H → ℝ) (p : Vertex n) (d : EdgeOrientation) :
    (supportNetwork H).multiplierFlux m (.inl p) d =
      nativeFlux (multiplierDensities H m) d p := by
  classical
  rw [PositionNetwork.multiplierFlux_eq_sums, nativeFlux_eq_incidence _ (multiplierDensities_supported H m)]
  simp only [Fintype.sum_sum_type, supportNetwork, Sum.inl.injEq, reduceCtorEq, and_false, ite_false,
    Finset.sum_const_zero, add_zero]
  rw [sum_boundedMultiplier H m edgeSource d p, sum_boundedMultiplier H m edgeTarget d p,
    sum_rayMultiplier H m d p]
  ring

/-- The signed native densities are balanced exactly when the network
multipliers balance at all free nodes. -/
theorem multiplierDensities_balanced_iff (H : PositiveLatticeMeasure n)
    (m : SupportNetworkEdge H → ℝ) :
    (multiplierDensities H m).Balanced n ↔ ∀ p : Vertex n,
      (supportNetwork H).multiplierFlux m (.inl p) .vertical =
        (supportNetwork H).multiplierFlux m (.inl p) .horizontal ∧
      (supportNetwork H).multiplierFlux m (.inl p) .horizontal =
        (supportNetwork H).multiplierFlux m (.inl p) .diagonal := by
  simp only [multiplierFlux_supportNetwork_eq_nativeFlux]
  constructor
  · intro h p
    exact h p.val.1.val p.val.2.val p.property (Nat.le_of_lt_succ p.val.2.isLt)
  · intro h j i hji hin
    exact h (Vertex.chart n j i hji hin)

/-- The annihilator of the free position matrix is exactly native balance. -/
theorem vecMul_supportNetwork_freeMatrix_eq_zero_iff (H : PositiveLatticeMeasure n)
    (m : SupportNetworkEdge H → ℝ) :
    m ᵥ* (supportNetwork H).freeMatrix = 0 ↔ (multiplierDensities H m).Balanced n := by
  rw [PositionNetwork.vecMul_freeMatrix_eq_zero_iff, multiplierDensities_balanced_iff]

@[simp] theorem multiplierDensities_edgeWeight_of_present (H : PositiveLatticeMeasure n)
    (m : SupportNetworkEdge H → ℝ) (e : BoundedSupportEdge H) :
    edgeWeight (multiplierDensities H m) e.val = m (.inl e) := by
  rw [edgeWeight_multiplierDensities, boundedMultiplier, dite_eq_left e.property]

@[simp] theorem multiplierDensities_exitArray_of_present (H : PositiveLatticeMeasure n)
    (m : SupportNetworkEdge H → ℝ) (a : RaySupportEdge H) :
    PlanarPresentation.exitArray (multiplierDensities H m) a.val.1 a.val.2.val = m (.inr a) := by
  rw [exitArray_multiplierDensities, rayMultiplier, dite_eq_left a.property]

private def boundedDensityIndex (e : Edge n) : DensityIndex n := by
  rcases e with ⟨⟨d, p⟩, he⟩
  cases d with
  | vertical => exact .vertical p.val.1.val p.val.2.val he.1 he.2
  | horizontal => exact .horizontal p.val.1.val p.val.2.val he.1 he.2
  | diagonal => exact .diagonal p.val.1.val p.val.2.val he.1 he.2

private def rayDensityIndex (a : SupportAnchor n) : DensityIndex n :=
  match a.1 with
  | .vertical => .rayRight a.2.val (Nat.le_of_lt_succ a.2.isLt)
  | .horizontal => .rayDiagonal a.2.val (Nat.le_of_lt_succ a.2.isLt)
  | .diagonal => .rayLeft a.2.val (Nat.le_of_lt_succ a.2.isLt)

private theorem atIndex_boundedDensityIndex (D : LatticeDensities ℝ) (e : Edge n) :
    D.atIndex (boundedDensityIndex e) = edgeWeight D e := by
  rcases e with ⟨⟨d, p⟩, he⟩
  cases d <;> rfl

private theorem atIndex_rayDensityIndex (D : LatticeDensities ℝ) (a : SupportAnchor n) :
    D.atIndex (rayDensityIndex a) = PlanarPresentation.exitArray D a.1 a.2.val := by
  rcases a with ⟨d, k⟩
  cases d <;> rfl

private theorem forall_atIndex_of_edges_and_rays {P : DensityIndex n → Prop}
    (hEdge : ∀ e : Edge n, P (boundedDensityIndex e))
    (hRay : ∀ a : SupportAnchor n, P (rayDensityIndex a)) :
    ∀ i, P i := by
  intro i
  cases i with
  | vertical j i hji hin => exact hEdge (edgeAt .vertical j i ⟨hji, hin⟩)
  | horizontal j i hji hin => exact hEdge (edgeAt .horizontal j i ⟨hji, hin⟩)
  | diagonal j i hji hin => exact hEdge (edgeAt .diagonal j i ⟨hji, hin⟩)
  | rayLeft k hk => exact hRay (.diagonal, ⟨k, Nat.lt_succ_of_le hk⟩)
  | rayRight k hk => exact hRay (.vertical, ⟨k, Nat.lt_succ_of_le hk⟩)
  | rayDiagonal k hk => exact hRay (.horizontal, ⟨k, Nat.lt_succ_of_le hk⟩)

/-- The extended multipliers vanish wherever the base measure vanishes. -/
theorem multiplierDensities_support (H : PositiveLatticeMeasure n) (m : SupportNetworkEdge H → ℝ) :
    Function.support ((multiplierDensities H m).atIndex : DensityIndex n → ℝ) ⊆ H.support := by
  have hz : ∀ i : DensityIndex n, H.val.atIndex i = 0 → (multiplierDensities H m).atIndex i = 0 := by
    apply forall_atIndex_of_edges_and_rays
    · intro e
      rw [atIndex_boundedDensityIndex, atIndex_boundedDensityIndex, edgeWeight_multiplierDensities]
      intro he
      simp [boundedMultiplier, he]
    · intro a
      rw [atIndex_rayDensityIndex, atIndex_rayDensityIndex, exitArray_multiplierDensities]
      intro ha
      simp [rayMultiplier, ha]
  intro i hm h0
  exact hm (hz i h0)

/-- Read signed densities as multipliers on the edges of the support network. -/
def readSupportMultipliers (H : PositiveLatticeMeasure n) (D : LatticeDensities ℝ) :
    SupportNetworkEdge H → ℝ
  | .inl e => edgeWeight D e.val
  | .inr a => PlanarPresentation.exitArray D a.val.1 a.val.2.val

@[simp] theorem readSupportMultipliers_multiplierDensities (H : PositiveLatticeMeasure n)
    (m : SupportNetworkEdge H → ℝ) : readSupportMultipliers H (multiplierDensities H m) = m := by
  funext e
  cases e with
  | inl e => exact multiplierDensities_edgeWeight_of_present H m e
  | inr a => exact multiplierDensities_exitArray_of_present H m a

/-- Restriction and extension recover a signed density supported on the base measure. -/
theorem multiplierDensities_readSupportMultipliers (H : PositiveLatticeMeasure n)
    (D : LatticeDensities ℝ) (hD : D.Supported n)
    (hSupport : Function.support (D.atIndex : DensityIndex n → ℝ) ⊆ H.support) :
    multiplierDensities H (readSupportMultipliers H D) = D := by
  apply LatticeDensities.eq_of_atIndex_eq (multiplierDensities_supported H _) hD
  funext i
  have zeroAt (j : DensityIndex n) (hj : H.val.atIndex j = 0) : D.atIndex j = 0 := by
    by_contra h
    exact (hSupport h) hj
  apply forall_atIndex_of_edges_and_rays _ _ i
  · intro e
    rw [atIndex_boundedDensityIndex, atIndex_boundedDensityIndex, edgeWeight_multiplierDensities]
    unfold boundedMultiplier
    split
    · rfl
    · rename_i he
      have hz : H.val.atIndex (boundedDensityIndex e) = 0 := by
        rw [atIndex_boundedDensityIndex]
        exact Classical.not_not.mp he
      have hd := zeroAt (boundedDensityIndex e) hz
      rw [atIndex_boundedDensityIndex] at hd
      exact hd.symm
  · intro a
    rw [atIndex_rayDensityIndex, atIndex_rayDensityIndex, exitArray_multiplierDensities]
    unfold rayMultiplier
    split
    · rfl
    · rename_i ha
      have hz : H.val.atIndex (rayDensityIndex a) = 0 := by
        rw [atIndex_rayDensityIndex]
        exact Classical.not_not.mp ha
      have hd := zeroAt (rayDensityIndex a) hz
      rw [atIndex_rayDensityIndex] at hd
      exact hd.symm

end QtSelection.LR.Hive.Measure.Inflation
