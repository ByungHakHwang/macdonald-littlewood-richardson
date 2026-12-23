import QtSelection.LR.Hive.Measure.Planar.Presentation

/-!
# Bounded planar density from node fluxes

Each half-open segment contributes a positive jump at its lower endpoint
and a negative jump at its upper endpoint. Subtracting the outgoing rays
from a node's flux leaves the jumps of the bounded segments. In the
third direction the orientation is towards the lower endpoint.
-/

namespace QtSelection.LR.Hive.Measure.PlanarPresentation

open Saturation

variable {n : ℕ} {V E : Type*} [Fintype V] [Fintype E]

/-- Coordinate increasing along the half-open intervals of one line. -/
def prefixAxis (d : EdgeOrientation) (p : ℝ × ℝ) : ℝ :=
  match d with
  | .vertical => p.2
  | .horizontal | .diagonal => p.1

/-- `p` is on the line of `x` at or before `x` in the interval coordinate. -/
def PrefixGate (d : EdgeOrientation) (x p : ℝ × ℝ) : Prop :=
  lineCoordinate d x = lineCoordinate d p ∧ prefixAxis d p ≤ prefixAxis d x

/-- The prefix sum of the signed fluxes of bounded segments. -/
noncomputable def fluxPrefix (P : PlanarPresentation n V E) (d : EdgeOrientation)
    (x : ℝ × ℝ) : ℝ :=
  open Classical in
  ∑ v ∈ Finset.univ.filter (fun v ↦ PrefixGate d x (P.point v)), (P.flux d v - P.ray d v)

private theorem halfOpen_indicator_sub {a b t : ℝ} (h : a < b) (sameLine : Prop) (w : ℝ) :
    ∀ (inside : Decidable (sameLine ∧ a ≤ t ∧ t < b))
      (low : Decidable (sameLine ∧ a ≤ t)) (high : Decidable (sameLine ∧ b ≤ t)),
      @ite ℝ _ inside w 0 = @ite ℝ _ low w 0 - @ite ℝ _ high w 0 := by
  intro inside low high
  by_cases hs : sameLine
  · by_cases hb : b ≤ t
    · simp [hs, hb, h.le.trans hb, not_lt.mpr hb]
    · simp [hs, hb, lt_of_not_ge hb]
  · simp [hs]

open Classical in
private theorem onSegment_eq_signed_prefix_sub {d : EdgeOrientation} {p q x : ℝ × ℝ}
    (h : OrientedSegment d p q) (w : ℝ) :
    (if OnSegment d p q x then w else 0) =
    if d = .diagonal then
      -((if PrefixGate d x p then w else 0) - (if PrefixGate d x q then w else 0))
    else (if PrefixGate d x p then w else 0) - (if PrefixGate d x q then w else 0) := by
  have hLine := h.1
  cases d with
  | vertical =>
    simp [OnSegment, PrefixGate, prefixAxis, ← hLine]
    exact halfOpen_indicator_sub h.2 (lineCoordinate .vertical x = lineCoordinate .vertical p) w _ _ _
  | horizontal =>
    simp [OnSegment, PrefixGate, prefixAxis, ← hLine]
    exact halfOpen_indicator_sub h.2 (lineCoordinate .horizontal x = lineCoordinate .horizontal p) w _ _ _
  | diagonal =>
    simp [OnSegment, PrefixGate, prefixAxis, ← hLine, neg_sub]
    exact halfOpen_indicator_sub h.2 (lineCoordinate .diagonal x = lineCoordinate .diagonal p) w _ _ _

open Classical in
private theorem sum_endpoint_prefix (P : PlanarPresentation n V E) (endpt : E → V)
    (d : EdgeOrientation) (x : ℝ × ℝ) :
    (∑ v ∈ Finset.univ.filter (fun v ↦ PrefixGate d x (P.point v)),
      ∑ e, if P.direction e = d ∧ endpt e = v then P.weight e else 0) =
    ∑ e, if P.direction e = d ∧ PrefixGate d x (P.point (endpt e)) then P.weight e else 0 := by
  have h := Finset.sum_fiberwise_eq_sum_filter Finset.univ
    (Finset.univ.filter (fun v ↦ PrefixGate d x (P.point v))) endpt
    (fun e ↦ if P.direction e = d then P.weight e else 0)
  simpa only [Finset.sum_filter, Finset.mem_filter, Finset.mem_univ, true_and, ← ite_and,
    and_comm] using h

open Classical in
private theorem fluxPrefix_eq_sum_endpoint_sub (P : PlanarPresentation n V E) (d : EdgeOrientation)
    (x : ℝ × ℝ) :
    P.fluxPrefix d x =
      (∑ e, if P.direction e = d ∧ PrefixGate d x (P.point (P.source e)) then P.weight e else 0) -
      (∑ e, if P.direction e = d ∧ PrefixGate d x (P.point (P.target e)) then P.weight e else 0) := by
  have hBounded (v : V) : P.flux d v - P.ray d v =
      (∑ e, if P.direction e = d ∧ P.source e = v then P.weight e else 0) -
      (∑ e, if P.direction e = d ∧ P.target e = v then P.weight e else 0) := by
    unfold flux
    abel
  unfold fluxPrefix
  simp_rw [hBounded, Finset.sum_sub_distrib, P.sum_endpoint_prefix]

/-- The half-open density equals the flux prefix on its line, with the
sign reversed in the third direction. -/
theorem densityAt_eq_signed_fluxPrefix (P : PlanarPresentation n V E) (d : EdgeOrientation)
    (x : ℝ × ℝ) :
    P.densityAt d x = if d = .diagonal then -(P.fluxPrefix d x) else P.fluxPrefix d x := by
  classical
  let source (e : E) :=
    if P.direction e = d ∧ PrefixGate d x (P.point (P.source e)) then P.weight e else 0
  let target (e : E) :=
    if P.direction e = d ∧ PrefixGate d x (P.point (P.target e)) then P.weight e else 0
  have hEach (e : E) :
      (if P.direction e = d ∧ OnSegment d (P.point (P.source e)) (P.point (P.target e)) x
        then P.weight e else 0) =
      if d = .diagonal then -(source e - target e) else source e - target e := by
    by_cases he : P.direction e = d
    · have ha := P.aligned e
      rw [he] at ha
      simpa only [he, true_and, source, target] using onSegment_eq_signed_prefix_sub ha (x := x) (P.weight e)
    · simp [source, target, he]
  rw [P.fluxPrefix_eq_sum_endpoint_sub]
  change _ = if d = .diagonal then -((∑ e, source e) - (∑ e, target e))
    else (∑ e, source e) - (∑ e, target e)
  unfold densityAt
  simp_rw [hEach]
  by_cases hd : d = .diagonal
  · simp only [hd, ite_true, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
  · simp only [ite_eq_right hd, Finset.sum_sub_distrib]

/-- The density is unchanged when every nonzero bounded node flux has
the same prefix membership at both query points. -/
theorem densityAt_eq_of_prefixGate_iff (P : PlanarPresentation n V E) (d : EdgeOrientation)
    {x y : ℝ × ℝ}
    (hGate : ∀ v, P.flux d v - P.ray d v ≠ 0 →
      (PrefixGate d x (P.point v) ↔ PrefixGate d y (P.point v))) :
    P.densityAt d x = P.densityAt d y := by
  classical
  have hPrefix : P.fluxPrefix d x = P.fluxPrefix d y := by
    simp only [fluxPrefix, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : P.flux d v - P.ray d v = 0
    · simp [hv]
    · rw [hGate v hv]
  rw [P.densityAt_eq_signed_fluxPrefix, P.densityAt_eq_signed_fluxPrefix, hPrefix]

/-- Between two points on the same line, the density change is the signed
bounded flux on the interval with the first endpoint excluded. -/
theorem densityAt_sub_eq_signed_fluxInterval (P : PlanarPresentation n V E) (d : EdgeOrientation)
    {x y : ℝ × ℝ} (hLine : lineCoordinate d x = lineCoordinate d y)
    (hOrder : prefixAxis d x ≤ prefixAxis d y) :
    open Classical in
    let fluxInterval := ∑ v, if lineCoordinate d y = lineCoordinate d (P.point v) ∧
        prefixAxis d x < prefixAxis d (P.point v) ∧ prefixAxis d (P.point v) ≤ prefixAxis d y
      then P.flux d v - P.ray d v else 0
    P.densityAt d y - P.densityAt d x =
      if d = .diagonal then -fluxInterval else fluxInterval := by
  classical
  have hPrefix : P.fluxPrefix d y - P.fluxPrefix d x =
      ∑ v, if lineCoordinate d y = lineCoordinate d (P.point v) ∧
          prefixAxis d x < prefixAxis d (P.point v) ∧ prefixAxis d (P.point v) ≤ prefixAxis d y
        then P.flux d v - P.ray d v else 0 := by
    unfold fluxPrefix
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [PrefixGate, hLine]
    by_cases hle : prefixAxis d (P.point v) ≤ prefixAxis d x
    · simp [hle, hle.trans hOrder, not_lt.mpr hle]
    · simp [hle, lt_of_not_ge hle]
      exact (ite_eq_ite _ _ _).mpr trivial
  dsimp only
  rw [P.densityAt_eq_signed_fluxPrefix, P.densityAt_eq_signed_fluxPrefix, ← hPrefix]
  by_cases hd : d = .diagonal
  · simp only [hd, ite_true]
    abel
  · simp [hd]

end QtSelection.LR.Hive.Measure.PlanarPresentation
