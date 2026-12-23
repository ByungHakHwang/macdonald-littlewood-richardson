import QtSelection.ContentRule.Readings
import QtSelection.LR.Hive.Measure.LatticeHalfEdgeEndpoints
import QtSelection.LR.Hive.Measure.RadialMeasure

/-!
# Walks in the support of a hive measure

The measure of a labelling of the triangle assigns a density to each of the six
half-edges at a lattice point. The half-edges are numbered clockwise. We define the
turns of a walk that are admissible for the support of the measure, the flux and the
densities of the straight strands at a lattice point, and the crossing of two measures.
-/

noncomputable section

namespace QtSelection.ContentRule

open QtSelection.LR QtSelection.LR.Hive QtSelection.LR.Hive.Measure QtSelection.LR.Hive.Fulton
  QtSelection.LR.Hive.Fulton.UnitHexagon QtSelection.LR.Hive.Saturation

variable {n : ℕ}

/-- The density of the measure of a labelling on a half-edge at a lattice point. -/
def weight (f : Vertex n → ℝ) (p : Vertex n) (e : VertexHalfEdge EdgeOrientation) : ℝ :=
  (LatticeDensities.fromLabels f).vertexHalfEdgeWeight p e

/-- A walk that arrives on the half-edge `a` may leave on the half-edge `c`. -/
def AdmissibleTurn (f : Vertex n → ℝ) (p : Vertex n) (a c : Fin 6) : Prop :=
  c = a + 2 ∨ c = a + 3 ∨
    (c = a + 4 ∧ 0 < weight f p (radialHalfEdge (a + 2))) ∨
    (c = a + 5 ∧ 0 < weight f p (radialHalfEdge (a + 2)) ∧
      0 < weight f p (radialHalfEdge (a + 3))) ∨
    (c = a ∧ 0 < weight f p (radialHalfEdge (a + 2)) ∧
      0 < weight f p (radialHalfEdge (a + 3)) ∧ 0 < weight f p (radialHalfEdge (a + 4)))

/-- One step of a walk with admissible turns along unit edges in the support. A state
consists of a lattice point and the half-edge on which the walk has arrived there. -/
def WalkStep (f : Vertex n → ℝ) (s t : Vertex n × Fin 6) : Prop :=
  ∃ c, AdmissibleTurn f s.1 s.2 c ∧ 0 < weight f s.1 (radialHalfEdge c) ∧
    UnitHalfEdgeStep s.1 t.1 (radialHalfEdge c) ∧ t.2 = c + 3

/-- The outgoing minus the incoming density at a lattice point, in any direction. -/
def flux (f : Vertex n → ℝ) (p : Vertex n) : ℝ :=
  weight f p (true, .vertical) - weight f p (false, .vertical)

/-- The density of the straight strand of the direction `d` at a lattice point. -/
def through (f : Vertex n → ℝ) (p : Vertex n) (d : EdgeOrientation) : ℝ :=
  min (weight f p (true, d)) (weight f p (false, d))

/-- The labellings with nonnegative densities whose support lies in the support of `f`. -/
def supportCone (f : Vertex n → ℝ) : Set (Vertex n → ℝ) :=
  {g | g ∈ Cone.positiveHiveLabels n ∧ ∀ p e, weight f p e = 0 → weight g p e = 0}

/-- A straight strand of `f` crosses a straight strand of `g` in the next direction. -/
def Crosses (f g : Vertex n → ℝ) : Prop :=
  ∃ p d, 0 < through f p d ∧ 0 < through g p d.ccw

/-- The rows of the three partitions on the sides of the triangle. -/
def labelRows (f : Vertex n → ℝ) : Role × Fin n → ℝ
  | (.left, i) => f (Vertex.chart n 0 (i + 1) (by omega) (by omega)) -
      f (Vertex.chart n 0 i (by omega) (by omega))
  | (.right, i) => f (Vertex.chart n (i + 1) n (by omega) le_rfl) -
      f (Vertex.chart n i n (by omega) le_rfl)
  | (.output, i) => f (Vertex.chart n (i + 1) (i + 1) le_rfl (by omega)) -
      f (Vertex.chart n i i le_rfl (by omega))

end QtSelection.ContentRule
