import QtSelection.LR.Hive.Measure.Planar.Rigidity
import QtSelection.LR.Hive.Measure.Planar.LatticePresentation
import QtSelection.LR.Hive.Measure.Planar.BranchLattice

/-!
# The planar measure of an LR-one hive

The canonical unit-segment presentation of a hive is rigid against
competitors with arbitrary real internal coordinates. In any such
competitor, nodes carrying two independent positive directions already
lie on the original lattice.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation

/-- Sampling the canonical unit-edge presentation recovers the original
lattice measure on all bounded edges and rays. -/
theorem sample_latticePresentation {n : ℕ} (D : PositiveLatticeMeasure n) :
    (latticePresentation D).sample = D.val := by
  classical
  have hEdge (d : EdgeOrientation) (j i : ℕ) :
      edgeArray (latticePresentation D).sample d j i = edgeArray D.val d j i := by
    rw [PlanarPresentation.sample_edgeArray]
    change (latticePresentation D).densityAt d ((j : ℝ), (i : ℝ)) = _
    rw [latticePresentation_densityAt]
    cases d <;> rfl
  have hExit (d : EdgeOrientation) (k : ℕ) :
      PlanarPresentation.exitArray (latticePresentation D).sample d k =
        PlanarPresentation.exitArray D.val d k := by
    rw [PlanarPresentation.sample_exitArray, latticePresentation_hasExits]
    by_cases hk : k ≤ n
    · exact PlanarPresentation.extendExit_natCast _ hk
    · have hz (l : Fin (n + 1)) : (l.val : ℝ) ≠ (k : ℝ) := by
        intro h
        have he : l.val = k := Nat.cast_injective h
        exact hk (he ▸ Nat.le_of_lt_succ l.isLt)
      have hOut := Nat.lt_of_not_ge hk
      have hZero : PlanarPresentation.exitArray D.val d k = 0 := by
        cases d
        · exact D.property.1.rightExit_zero k hOut
        · exact D.property.1.diagonalExit_zero k hOut
        · exact D.property.1.leftExit_zero k hOut
      simp [PlanarPresentation.extendExit, hz, hZero]
  apply LatticeDensities.ext
  · exact funext fun j ↦ funext fun i ↦ hEdge .vertical j i
  · exact funext fun j ↦ funext fun i ↦ hEdge .horizontal j i
  · exact funext fun j ↦ funext fun i ↦ hEdge .diagonal j i
  · exact funext (hExit .diagonal)
  · exact funext (hExit .vertical)
  · exact funext (hExit .horizontal)

namespace PlanarPresentation

variable {n : ℕ} {lam mu nu : YoungDiagram}
variable {V E : Type*} [Fintype V] [Fintype E]

/-- The canonical unit-edge planar presentation of a multiplicity-one
hive has the same densities as any balanced real planar presentation
with its exit points and weights. The statement applies at every real
point and in every direction. -/
theorem densityAt_eq_hive_of_LR_one
    (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) (hnu : nu.colLen 0 ≤ n)
    (hOne : coefficient lam mu nu = 1)
    (f : Cone.positiveHiveLabels n)
    (hBoundary : boundaryMap f.val = realBoundary (shapeBoundary n lam mu nu))
    (P : PlanarPresentation n V E) (hP : P.Balanced)
    (hE : P.HasExits (LatticeDensities.fromLabels f.val))
    (d : EdgeOrientation) (x : ℝ × ℝ) :
    P.densityAt d x =
      (latticePresentation (positiveLabelsEquivLatticeMeasures n f)).densityAt d x := by
  let A := positiveLabelsEquivLatticeMeasures n f
  exact P.densityAt_eq_of_LR_one hlam hmu hnu hOne hBoundary (latticePresentation A)
    hP (latticePresentation_balanced A) hE (latticePresentation_hasExits A) d x

/-- Any crossing of two positive supporting lines is integral, even if
neither of the two segments was subdivided at the crossing. -/
theorem exists_gridPoint_of_LR_one_of_positiveLines
    (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) (hnu : nu.colLen 0 ≤ n)
    (hOne : coefficient lam mu nu = 1)
    (f : Cone.positiveHiveLabels n)
    (hBoundary : boundaryMap f.val = realBoundary (shapeBoundary n lam mu nu))
    (P : PlanarPresentation n V E) (hP : P.Balanced)
    (hE : P.HasExits (LatticeDensities.fromLabels f.val))
    {x : ℝ × ℝ} (hx : InTriangle (n : ℝ) x) {d e : EdgeOrientation} (hne : d ≠ e)
    (hd : P.HasPositiveLine x d) (he : P.HasPositiveLine x e) :
    ∃ p : ℕ × ℕ, x = integerPoint p := by
  let Q := latticePresentation (positiveLabelsEquivLatticeMeasures n f)
  let q (p : Vertex n) : ℕ × ℕ := (p.val.1.val, p.val.2.val)
  have hGrid (p : Vertex n) : Q.point p = integerPoint (q p) := rfl
  exact P.exists_gridPoint_of_positiveLines Q q hGrid
    (P.densityAt_eq_hive_of_LR_one hlam hmu hnu hOne f hBoundary hP hE) hE hx hne hd he

/-- In a balanced real presentation with the exits of a multiplicity-one
hive, a node with two distinct positive directions lies on the original
unscaled hive lattice. This includes all branch points. -/
theorem exists_gridPoint_of_LR_one
    (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) (hnu : nu.colLen 0 ≤ n)
    (hOne : coefficient lam mu nu = 1)
    (f : Cone.positiveHiveLabels n)
    (hBoundary : boundaryMap f.val = realBoundary (shapeBoundary n lam mu nu))
    (P : PlanarPresentation n V E) (hP : P.Balanced)
    (hE : P.HasExits (LatticeDensities.fromLabels f.val))
    {v : V} {d e : EdgeOrientation} (hne : d ≠ e)
    (hd : P.IncidentDirection v d) (he : P.IncidentDirection v e) :
    ∃ p : ℕ × ℕ, P.point v = integerPoint p := by
  exact P.exists_gridPoint_of_LR_one_of_positiveLines hlam hmu hnu hOne f hBoundary hP hE
    (P.inside v) hne (P.hasPositiveLine_of_incidentDirection hd)
    (P.hasPositiveLine_of_incidentDirection he)

end PlanarPresentation

end QtSelection.LR.Hive.Measure
