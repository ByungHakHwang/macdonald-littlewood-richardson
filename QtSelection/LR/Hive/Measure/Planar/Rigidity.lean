import QtSelection.LR.Hive.Measure.Planar.Assembly
import QtSelection.LR.Hive.Measure.Planar.Rescale

/-!
# Rigidity of finite planar presentations of LR-one exit data

To compare densities at an arbitrary real point, refine both configurations
and the query together. Their samples are then two positive balanced
lattice measures with the dilated exit data of the same LR-one hive.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation

namespace PlanarPresentation

/-- There is at most one balanced planar measure presented by finitely many
segments and rays with the exit data of an LR-one hive. The equality is on
directional densities, independently of the choice and subdivision of the
presenting segments. -/
theorem densityAt_eq_of_LR_one
    {n : ℕ} {lam mu nu : YoungDiagram}
    (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) (hnu : nu.colLen 0 ≤ n)
    (hOne : coefficient lam mu nu = 1)
    {f : Vertex n → ℝ}
    (hBoundary : boundaryMap f = realBoundary (shapeBoundary n lam mu nu))
    {V E W F : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    (P : PlanarPresentation n V E) (Q : PlanarPresentation n W F)
    (hP : P.Balanced) (hQ : Q.Balanced)
    (hEP : P.HasExits (LatticeDensities.fromLabels f))
    (hEQ : Q.HasExits (LatticeDensities.fromLabels f))
    (d : EdgeOrientation) (x : ℝ × ℝ) :
    P.densityAt d x = Q.densityAt d x := by
  classical
  by_cases hx : InTriangle (n : ℝ) x
  · let points : V ⊕ (W ⊕ Unit) → ℝ × ℝ
      | .inl v => P.point v
      | .inr (.inl w) => Q.point w
      | .inr (.inr ()) => x
    have hInside (v : V ⊕ (W ⊕ Unit)) : InTriangle (n : ℝ) (points v) := by
      rcases v with v | (w | u)
      · exact P.inside v
      · exact Q.inside w
      · cases u
        exact hx
    obtain ⟨T⟩ := DilationRefinement.exists_of_inside points hInside
    let eP : V → V ⊕ (W ⊕ Unit) := .inl
    let eQ : W → V ⊕ (W ⊕ Unit) := fun w ↦ .inr (.inl w)
    let query : V ⊕ (W ⊕ Unit) := .inr (.inr ())
    let D := LatticeDensities.fromLabels f
    let P' := P.refine D hEP T eP (fun _ ↦ rfl)
    let Q' := Q.refine D hEQ T eQ (fun _ ↦ rfl)
    have hP' : P'.Balanced := (P.balanced_refine_iff D hEP T eP (fun _ ↦ rfl)).mpr hP
    have hQ' : Q'.Balanced := (Q.balanced_refine_iff D hEQ T eQ (fun _ ↦ rfl)).mpr hQ
    let m := P'.toLatticeMeasure (q := fun v ↦ T.lattice (eP v)) (fun _ ↦ rfl) hP'
    let m' := Q'.toLatticeMeasure (q := fun w ↦ T.lattice (eQ w)) (fun _ ↦ rfl) hQ'
    let target := (dilateExitCoordinate T.scale (leftRay f),
      dilateExitCoordinate T.scale (rightRay f), dilateExitCoordinate T.scale (diagonalRay f))
    have hD : D.Supported n := LatticeDensities.supported_fromLabels f
    have hPm (d' : EdgeOrientation) (k : ℕ) :
        exitArray m.val d' k = dilateExitCoordinate T.scale (exitArray D d') k := by
      rw [show m.val = P'.sample from rfl, sample_exitArray]
      exact P.exitAt_refine_natCast_of_supported D hEP T eP (fun _ ↦ rfl) hD d' k
    have hQm (d' : EdgeOrientation) (k : ℕ) :
        exitArray m'.val d' k = dilateExitCoordinate T.scale (exitArray D d') k := by
      rw [show m'.val = Q'.sample from rfl, sample_exitArray]
      exact Q.exitAt_refine_natCast_of_supported D hEQ T eQ (fun _ ↦ rfl) hD d' k
    have hm : m.val.exits = target :=
      Prod.ext (funext (hPm .diagonal))
        (Prod.ext (funext (hPm .vertical)) (funext (hPm .horizontal)))
    have hm' : m'.val.exits = target :=
      Prod.ext (funext (hQm .diagonal))
        (Prod.ext (funext (hQm .vertical)) (funext (hQm .horizontal)))
    obtain ⟨uniqueMeasure, _, hUnique⟩ :=
      existsUnique_latticeMeasure_at_dilated_exits T.scale_pos hlam hmu hnu hOne hBoundary
    have heq : m.val = m'.val :=
      congrArg Subtype.val ((hUnique m hm).trans (hUnique m' hm').symm)
    have hv := congrArg (fun A : LatticeDensities ℝ ↦
      edgeArray A d (T.lattice query).1 (T.lattice query).2) heq
    calc
      P.densityAt d x = P'.densityAt d (natPoint (T.lattice query)) :=
        (P.densityAt_refine D hEP T eP (fun _ ↦ rfl) d query).symm
      _ = edgeArray m.val d (T.lattice query).1 (T.lattice query).2 := by
        rw [show m.val = P'.sample from rfl, sample_edgeArray]
        rfl
      _ = edgeArray m'.val d (T.lattice query).1 (T.lattice query).2 := hv
      _ = Q'.densityAt d (natPoint (T.lattice query)) := by
        rw [show m'.val = Q'.sample from rfl, sample_edgeArray]
        rfl
      _ = Q.densityAt d x := Q.densityAt_refine D hEQ T eQ (fun _ ↦ rfl) d query
  · rw [P.densityAt_eq_zero_of_not_inside hx, Q.densityAt_eq_zero_of_not_inside hx]

end PlanarPresentation

end QtSelection.LR.Hive.Measure
