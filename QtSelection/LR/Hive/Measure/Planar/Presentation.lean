import QtSelection.LR.Hive.Measure.RationalPlacement
import QtSelection.LR.Hive.Measure.ExitFibre

/-!
# Finite presentations of planar balanced measures

The vertices carry real chart coordinates. Directed segments and outgoing
rays carry nonnegative densities. Several incident segments can have the
same direction. Each contributes its density to the balance equation.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation

/-- The directions of the chart lines together with the order of their endpoints. -/
def OrientedSegment {R : Type*} [Sub R] [LT R]
    (d : EdgeOrientation) (p q : R × R) : Prop :=
  lineCoordinate d p = lineCoordinate d q ∧
    match d with
    | .vertical => p.2 < q.2
    | .horizontal => p.1 < q.1
    | .diagonal => q.1 < p.1

/-- Membership in the chart triangle. -/
def InTriangle {R : Type*} [Preorder R] [Zero R] (s : R) (p : R × R) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ s

/-- The half-open interval that records the density of a segment. For the
third direction the smaller coordinate belongs to the target end. -/
def OnSegment {R : Type*} [Sub R] [Preorder R]
    (d : EdgeOrientation) (p q x : R × R) : Prop :=
  lineCoordinate d x = lineCoordinate d p ∧
    match d with
    | .vertical => p.2 ≤ x.2 ∧ x.2 < q.2
    | .horizontal => p.1 ≤ x.1 ∧ x.1 < q.1
    | .diagonal => q.1 ≤ x.1 ∧ x.1 < p.1

/-- A half-open segment spanned by points of the triangle lies in the triangle. -/
theorem OrientedSegment.inTriangle_onSegment
    {s : ℝ} {d : EdgeOrientation} {p q x : ℝ × ℝ}
    (h : OrientedSegment d p q) (hp : InTriangle s p) (hq : InTriangle s q)
    (hx : OnSegment d p q x) : InTriangle s x := by
  cases d with
  | vertical =>
    have he : x.1 = p.1 := hx.1
    exact ⟨he.symm ▸ hp.1, (he.symm ▸ hp.2.1).trans hx.2.1, hx.2.2.le.trans hq.2.2⟩
  | horizontal =>
    have he : x.2 = p.2 := hx.1
    have he' : p.2 = q.2 := h.1
    exact ⟨hp.1.trans hx.2.1, hx.2.2.le.trans (hq.2.1.trans_eq (he.trans he').symm),
      he.le.trans hp.2.2⟩
  | diagonal =>
    have hxp : x.2 - x.1 = p.2 - p.1 := hx.1
    have hnonnegative : 0 ≤ x.1 := hq.1.trans hx.2.1
    have hle : x.1 ≤ x.2 := sub_nonneg.mp (hxp.symm ▸ sub_nonneg.mpr hp.2.1)
    have hsecond : x.2 ≤ p.2 := by
      calc
        x.2 = (p.2 - p.1) + x.1 := by rw [← hxp, sub_add_cancel]
        _ ≤ (p.2 - p.1) + p.1 := add_le_add_right hx.2.2.le _
        _ = p.2 := sub_add_cancel _ _
    exact ⟨hnonnegative, hle, hsecond.trans hp.2.2⟩

/-- A finite presentation of a planar measure with only outward rays and
with no second-direction ray at the origin. -/
structure PlanarPresentation (n : ℕ) (V E : Type*) [Fintype E] where
  point : V → ℝ × ℝ
  inside (v : V) : InTriangle (n : ℝ) (point v)
  source : E → V
  target : E → V
  direction : E → EdgeOrientation
  aligned (e : E) : OrientedSegment (direction e) (point (source e)) (point (target e))
  weight : E → ℝ
  ray : EdgeOrientation → V → ℝ
  weight_nonneg (e : E) : 0 ≤ weight e
  ray_nonneg (d : EdgeOrientation) (v : V) : 0 ≤ ray d v
  right_anchor (v : V) : ray .vertical v ≠ 0 → (point v).2 = (n : ℝ)
  diagonal_anchor (v : V) : ray .horizontal v ≠ 0 → (point v).1 = (point v).2
  left_anchor (v : V) : ray .diagonal v ≠ 0 → (point v).1 = 0
  diagonal_origin (v : V) : (point v).1 = 0 → ray .horizontal v = 0

namespace PlanarPresentation

variable {n : ℕ} {V E : Type*} [Fintype E]

/-- The flux of a particular oriented direction at a node. -/
noncomputable def flux (P : PlanarPresentation n V E) (d : EdgeOrientation) (v : V) : ℝ :=
  open Classical in
  P.ray d v + (∑ e, if P.direction e = d ∧ P.source e = v then P.weight e else 0) -
    (∑ e, if P.direction e = d ∧ P.target e = v then P.weight e else 0)

/-- The three directed fluxes agree at every node. -/
def Balanced (P : PlanarPresentation n V E) : Prop :=
  ∀ v, P.flux .vertical v = P.flux .horizontal v ∧
    P.flux .horizontal v = P.flux .diagonal v

/-- The density in one direction at a point of the half-open segments. -/
noncomputable def densityAt (P : PlanarPresentation n V E) (d : EdgeOrientation) (x : ℝ × ℝ) : ℝ :=
  open Classical in
  ∑ e, if P.direction e = d ∧ OnSegment d (P.point (P.source e)) (P.point (P.target e)) x
    then P.weight e else 0

theorem densityAt_eq_zero_of_not_inside (P : PlanarPresentation n V E)
    {x : ℝ × ℝ} (hx : ¬ InTriangle (n : ℝ) x) (d : EdgeOrientation) :
    P.densityAt d x = 0 := by
  classical
  unfold densityAt
  apply Finset.sum_eq_zero
  intro e _
  apply ite_eq_right
  rintro ⟨he, h⟩
  have ha := P.aligned e
  rw [he] at ha
  exact hx (ha.inTriangle_onSegment (P.inside _) (P.inside _) h)

theorem densityAt_nonnegative (P : PlanarPresentation n V E) (d : EdgeOrientation) (x : ℝ × ℝ) :
    0 ≤ P.densityAt d x := by
  classical
  unfold densityAt
  exact Finset.sum_nonneg fun e _ ↦ by split_ifs <;> simp [P.weight_nonneg]

/-- The raw parameter of the exit point of a ray. -/
def rayCoordinate (d : EdgeOrientation) (p : ℝ × ℝ) : ℝ :=
  match d with
  | .vertical | .horizontal => p.1
  | .diagonal => p.2

variable [Fintype V]

/-- The total density of all rays in a direction with the given boundary coordinate. -/
noncomputable def exitAt (P : PlanarPresentation n V E) (d : EdgeOrientation) (x : ℝ) : ℝ :=
  open Classical in
  ∑ v, if rayCoordinate d (P.point v) = x then P.ray d v else 0

theorem exitAt_nonnegative (P : PlanarPresentation n V E) (d : EdgeOrientation) (x : ℝ) :
    0 ≤ P.exitAt d x := by
  classical
  unfold exitAt
  exact Finset.sum_nonneg fun v _ ↦ by split_ifs <;> simp [P.ray_nonneg]

/-- An exit array is interpreted as a point function on the real boundary. -/
noncomputable def extendExit (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), if (k.val : ℝ) = x then a k.val else 0

/-- Use the raw lattice coordinate on the three appropriate exit arrays. -/
def exitArray (D : LatticeDensities ℝ) : EdgeOrientation → ℕ → ℝ
  | .vertical => D.rightExit
  | .horizontal => D.diagonalExit
  | .diagonal => D.leftExit

/-- A presentation with the exit rays of a lattice measure. -/
def HasExits (P : PlanarPresentation n V E) (D : LatticeDensities ℝ) : Prop :=
  ∀ d x, P.exitAt d x = extendExit n (exitArray D d) x

theorem exitAt_pos_of_ray_ne_zero (P : PlanarPresentation n V E)
    {d : EdgeOrientation} {v : V} (hv : P.ray d v ≠ 0) :
    0 < P.exitAt d (rayCoordinate d (P.point v)) := by
  classical
  apply lt_of_lt_of_le ((P.ray_nonneg d v).lt_of_ne' hv)
  unfold exitAt
  have h := Finset.single_le_sum
    (f := fun u : V ↦ if rayCoordinate d (P.point u) = rayCoordinate d (P.point v)
      then P.ray d u else 0)
    (fun u _ ↦ by split_ifs <;> simp [P.ray_nonneg]) (Finset.mem_univ v)
  simpa using h

theorem exists_integral_rayCoordinate (P : PlanarPresentation n V E)
    {D : LatticeDensities ℝ} (hExits : P.HasExits D)
    {d : EdgeOrientation} {v : V} (hv : P.ray d v ≠ 0) :
    ∃ k : Fin (n + 1), (k.val : ℝ) = rayCoordinate d (P.point v) := by
  classical
  by_contra! h
  have hp := P.exitAt_pos_of_ray_ne_zero hv
  rw [hExits] at hp
  simp [extendExit, h] at hp

/-- Fixed integral exits force all positively weighted ray endpoints to have
integral coordinates. Internal node coordinates remain arbitrary real numbers. -/
theorem exists_integral_rayPoint (P : PlanarPresentation n V E)
    {D : LatticeDensities ℝ} (hExits : P.HasExits D)
    {d : EdgeOrientation} {v : V} (hv : P.ray d v ≠ 0) :
    ∃ j i : ℕ, P.point v = ((j : ℝ), (i : ℝ)) := by
  obtain ⟨k, hk⟩ := P.exists_integral_rayCoordinate hExits hv
  cases d with
  | vertical => exact ⟨k.val, n, Prod.ext hk.symm (P.right_anchor v hv)⟩
  | horizontal => exact ⟨k.val, k.val, Prod.ext hk.symm ((P.diagonal_anchor v hv).symm.trans hk.symm)⟩
  | diagonal => exact ⟨0, k.val, Prod.ext (by simpa using P.left_anchor v hv) hk.symm⟩

end PlanarPresentation

end QtSelection.LR.Hive.Measure
