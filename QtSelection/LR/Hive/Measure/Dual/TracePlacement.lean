import QtSelection.LR.Hive.Measure.Dual.NativeCoverage
import QtSelection.LR.Hive.Measure.Dual.ReflectedExit
import QtSelection.LR.Hive.Measure.Dual.AttachmentMap
import QtSelection.LR.Hive.Measure.Planar.MovedTrace

/-!
# Moving the signed support of the reflected hive

Every nonzero signed density is supported on a positive base edge or
ray. The exact reflected deflation covers these edges and has precisely
these rays. The extended positions therefore satisfy the line and
boundary equations needed for the moved trace identity.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone LatticePresentation

variable {m n : ℕ} {g : Hive m ℝ} {h : Hive n ℝ}

namespace ReflectedBoundaryMatch

variable (B : ReflectedBoundaryMatch g h)

/-- The displaced coordinate of a native vertex, read from the source
hive's signed dual placement. -/
noncomputable def movedPosition (w : activeKernel (hiveConstraint m) g.val)
    (v : Vertex n) : ℝ × ℝ :=
  extendedDualPoint g.val w.val (point v)

include B in
theorem base_output_pos (k : Fin m) : 0 < outputPart g.val (k.val + 1) := by
  rw [outputPart_succ_eq_rowLen B.sourceBoundary B.sourceOutputHeight.le]
  have hk : k.val < B.nu.colLen 0 := B.sourceOutputHeight.symm ▸ k.isLt
  have hp : (k.val, 0) ∈ B.nu := YoungDiagram.mem_iff_lt_colLen.mpr hk
  exact_mod_cast YoungDiagram.mem_iff_lt_rowLen.mp hp

include B in
private theorem base_sideLength_outputPart : outputPart g.val 1 = (n : ℝ) :=
  B.base_sideLength

private theorem base_density_pos_of_active_ne_zero (hh : h.val ∈ positiveHiveLabels n)
    (v : activeKernel (hiveConstraint n) h.val) (d : DensityIndex n) (hv : density v.val d ≠ 0) :
    0 < density h.val d := by
  by_contra! hz
  have heq := le_antisymm hz (density_nonnegative hh d)
  exact hv (density_eq_zero_of_activeKernel hh v.property d heq)

private def densityIndexOfEdge (e : Edge n) : DensityIndex n :=
  match e with
  | ⟨(.vertical, p), he⟩ => .vertical p.val.1.val p.val.2.val he.1 he.2
  | ⟨(.horizontal, p), he⟩ => .horizontal p.val.1.val p.val.2.val he.1 he.2
  | ⟨(.diagonal, p), he⟩ => .diagonal p.val.1.val p.val.2.val he.1 he.2

private theorem edgeWeight_eq_density (f : Vertex n → ℝ) (e : Edge n) :
    edgeWeight (LatticeDensities.fromLabels f) e = density f (densityIndexOfEdge e) := by
  rcases e with ⟨⟨d, p⟩, hp⟩
  cases d <;> rfl

/-- Every supported native edge keeps its line coordinate in the moved
placement. The proof uses the actual reflected deflation of the source. -/
theorem movedPosition_edge
    (hG : g.val ∈ positiveHiveLabels m) (hH : h.val ∈ positiveHiveLabels n)
    (hOne : coefficient B.lam B.mu B.nu = 1)
    (w : activeKernel (hiveConstraint m) g.val) (v : activeKernel (hiveConstraint n) h.val)
    (e : Edge n) (he : edgeWeight (LatticeDensities.fromLabels v.val) e ≠ 0) :
    lineCoordinate e.val.1 (movedPosition w (edgeSource e)) =
      lineCoordinate e.val.1 (movedPosition w (edgeTarget e)) := by
  let H : positiveHiveLabels n := ⟨h.val, hH⟩
  let D := positiveLabelsEquivLatticeMeasures n H
  have hM := B.base_sideLength_outputPart
  have hSample := reflectedDeflation_sample_eq_hive_of_LR_one hG hM B.base_output_pos
    B.sourceOutputHeight B.sourceLeftFits B.sourceRightFits B.dualRightFits B.dualLeftFits
    B.dualOutputHeight.le hOne B.sourceBoundary H B.dualBoundary
  have hSample' : (reflectedDeflation hG hM B.base_output_pos).sample = D.val := hSample
  have hZ := exists_integer_labels_of_LR_one B.sourceLeftFits B.sourceRightFits
    B.sourceOutputHeight.le hOne g B.sourceBoundary
  have hPos : 0 < edgeWeight D.val e := by
    change 0 < edgeWeight (LatticeDensities.fromLabels h.val) e
    rw [edgeWeight_eq_density]
    apply base_density_pos_of_active_ne_zero hH v
    rwa [edgeWeight_eq_density] at he
  obtain ⟨a, hd, hs, ht⟩ := reflectedDeflation_covers_native_edge hG hM B.base_output_pos
    (exists_integerPoint_of_integer_labels hG hZ) D hSample' e hPos
  change lineCoordinate e.val.1 (extendedDualPoint g.val w.val (point (edgeSource e))) =
      lineCoordinate e.val.1 (extendedDualPoint g.val w.val (point (edgeTarget e)))
  rw [← hd, lineCoordinate_extendedDualPoint_eq_of_covered hG w.property a hs,
    lineCoordinate_extendedDualPoint_eq_of_covered hG w.property a ht]

/-- The native vertex from which the reflected ray leaves. -/
def raySideVertex (r : Role) (k : Fin (n + 1)) : Vertex n :=
  match r with
  | .left => Vertex.left n k
  | .right => Vertex.right n k
  | .output => Vertex.diagonal n k

/-- The coordinate of a reflected ray whose raw boundary value is known. -/
def rayPosition (r : Role) (s z : ℝ) : ℝ × ℝ :=
  match r with
  | .left => (0, z)
  | .right => (z, s)
  | .output => (z, z)

/-- Any source row contributing to the original reflected ray gives
its moved position. Equal source rows have equal moved coordinates. -/
theorem movedPosition_ray_of_row
    (hG : g.val ∈ positiveHiveLabels m) (w : activeKernel (hiveConstraint m) g.val)
    (r : Role) (k : Fin (n + 1)) (i : Fin m)
    (hi : (B.sourceShape r).rowLen i.val = k.val) :
    movedPosition w (raySideVertex r k) =
      rayPosition r (boundaryRowPart w.val .diagonal 0) (boundaryRowPart w.val (sourceSide r) i.val) := by
  let a : DualNode m := .inr (boundaryGridEdge (sourceSide r) i)
  have hp := B.rowPart_eq r i.val
  rw [hi] at hp
  have hBase : reflectedDualPoint g.val a = point (raySideVertex r k) := by
    change reflectedDualPoint g.val (.inr (boundaryGridEdge (sourceSide r) i)) = _
    rw [reflectedDualPoint_boundary]
    cases r <;> simp only [sourceSide] at hp
    · change (0, boundaryRowPart g.val .horizontal i.val) = _
      rw [hp]
      simp [point, raySideVertex, Vertex.left]
    · change (boundaryRowPart g.val .vertical i.val, boundaryRowPart g.val .diagonal 0) = _
      rw [hp, B.base_sideLength]
      rfl
    · change (boundaryRowPart g.val .diagonal i.val, boundaryRowPart g.val .diagonal i.val) = _
      rw [hp]
      rfl
  change extendedDualPoint g.val w.val (point (raySideVertex r k)) = _
  rw [← hBase, extendedDualPoint_eq_of_node hG w.property]
  change reflectedDualPoint w.val (.inr (boundaryGridEdge (sourceSide r) i)) = _
  rw [reflectedDualPoint_boundary]
  cases r <;> rfl

private def rayDensityIndex (r : Role) (k : Fin (n + 1)) : DensityIndex n :=
  match r with
  | .left => .rayLeft k.val (Nat.le_of_lt_succ k.isLt)
  | .right => .rayRight k.val (Nat.le_of_lt_succ k.isLt)
  | .output => .rayDiagonal k.val (Nat.le_of_lt_succ k.isLt)

theorem rayRead_base_pos_of_active_ne_zero (hh : h.val ∈ positiveHiveLabels n)
    (v : activeKernel (hiveConstraint n) h.val) (r : Role) (k : Fin (n + 1))
    (hk : rayRead (LatticeDensities.fromLabels v.val) r k.val ≠ 0) :
    0 < rayRead (LatticeDensities.fromLabels h.val) r k.val := by
  have hV : rayRead (LatticeDensities.fromLabels v.val) r k.val =
      density v.val (rayDensityIndex r k) := by cases r <;> rfl
  have hH : rayRead (LatticeDensities.fromLabels h.val) r k.val =
      density h.val (rayDensityIndex r k) := by cases r <;> rfl
  rw [hH]
  exact base_density_pos_of_active_ne_zero hh v _ (hV ▸ hk)

include B in
theorem movedPosition_boundary (hG : g.val ∈ positiveHiveLabels m) (hH : h.val ∈ positiveHiveLabels n)
    (w : activeKernel (hiveConstraint m) g.val) (v : activeKernel (hiveConstraint n) h.val) :
    (LatticeDensities.fromLabels v.val).MovedBoundary (n := n) (movedPosition w)
      (boundaryRowPart w.val .diagonal 0) := by
  have moved (r : Role) (k : Fin (n + 1))
      (hk : rayRead (LatticeDensities.fromLabels v.val) r k.val ≠ 0) :
      ∃ z, movedPosition w (raySideVertex r k) =
        rayPosition r (boundaryRowPart w.val .diagonal 0) z := by
    obtain ⟨i, hi⟩ := B.exists_sourceRow_of_ray_pos (rayRead_base_pos_of_active_ne_zero hH v r k hk)
    exact ⟨_, B.movedPosition_ray_of_row hG w r k i hi⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨z, hz⟩ := moved .right k hk
    exact congrArg Prod.snd hz
  · intro k hk
    obtain ⟨z, hz⟩ := moved .output k hk
    exact (congrArg Prod.fst hz).trans (congrArg Prod.snd hz).symm
  · intro k hk
    obtain ⟨z, hz⟩ := moved .left k hk
    exact congrArg Prod.fst hz

end ReflectedBoundaryMatch

end QtSelection.LR.Hive.Measure.Inflation
