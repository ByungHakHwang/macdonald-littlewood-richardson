import QtSelection.LR.Horn.Spectra.SchubertPieriGapFrameAction

/-!
# Lifting and lowering a frame at separated horizontal pivots

An exact smaller frame extends to the weak larger condition by adding
the gap shear. In the open pivot chart the normalized columns recover
that shear, whose inverse restores the smaller position.
-/

noncomputable section

open Topology
open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Gr (n p : ℕ) := GrassmannianSpace (EuclideanSpace ℂ (Fin n)) p

variable {n p : ℕ}
variable (T : Finset (Fin n)) (hT : T.card = p) (s : Fin p → Fin n)

private abbrev t := T.orderEmbOfFin hT
private abbrev Gap := PieriPivotGap s (t T hT) → ℂ

/-- Read the horizontal gap coordinates of a plane in its pivot chart. -/
def grassmannianPieriGapRead (W : Gr n p) (F : Sq n) : Gap T hT s :=
  fun u ↦ grassmannianOrderedPivotMatrix T hT W F u.val.2 u.val.1

theorem continuousAt_grassmannianPieriGapRead (W : Gr n p) (F : Sq n) (h : GrassmannianPivotOpen T W F) :
    ContinuousAt (fun x : Gr n p × Sq n ↦ grassmannianPieriGapRead T hT s x.1 x.2) (W,F) := by
  apply continuousAt_pi.mpr
  intro u
  have hEval : Continuous (fun M : Matrix (Fin n) (Fin p) ℂ ↦ M u.val.2 u.val.1) :=
    continuous_id.matrix_elem u.val.2 u.val.1
  exact ContinuousAt.comp' (f := fun x : Gr n p × Sq n ↦ grassmannianOrderedPivotMatrix T hT x.1 x.2)
    hEval.continuousAt (continuousAt_grassmannianOrderedPivotMatrix T hT W F h)

/-- The shear lifts any exact smaller plane, and the original gap
coordinates are recovered by the larger chart. -/
theorem lift_grassmannianPieriGap (hs : StrictMono s) (hLe : ∀ i, t T hT i ≤ s i)
    (hSep : ∀ i j, i < j → s i < t T hT j) (W : Gr n p) (F : Sq n)
    (h : flagPosition ((grassmannianCoordinatePlane W).map F.mulVecLin) (coordinateHead n) = T)
    (z : Gap T hT s) :
    let F' := (1 + pieriPivotGapShearPart s (t T hT) z) * F
    GrassmannianPivotOpen T W F' ∧
      CoordinateHeadSchubertIncidence (Finset.univ.image s) ((grassmannianCoordinatePlane W).map F'.mulVecLin) ∧
      grassmannianPieriGapRead T hT s W F' = z := by
  let U := grassmannianCoordinatePlane W
  let N : Sq n := 1 + pieriPivotGapShearPart s (t T hT) z
  have hOpen : GrassmannianPivotOpen T W F := projectedPivotRead_surjective T W F h
  let B := grassmannianOrderedPivotMatrix T hT W F
  have hB := grassmannianOrderedPivotMatrix_pivot T hT W F hOpen
  have hRange := grassmannianOrderedPivotMatrix_range T hT W F hOpen
  have hWeak : CoordinateHeadSchubertIncidence (Finset.univ.image (t T hT)) B.mulVecLin.range := by
    intro a ha
    change _ ≤ Module.finrank ℂ ↥((grassmannianOrderedPivotMatrix T hT W F).mulVecLin.range ⊓ coordinateHead n a)
    rw [hRange, finrank_inf_eq_card_flagPosition_prefix _ _ (monotone_coordinateHead n) finrank_coordinateHead a ha,
      h, image_orderEmbOfFin_univ T hT]
  have hSup := (coordinateHeadSchubertIncidence_iff_normalized_column_support (t T hT) (t T hT)
    (t T hT).strictMono (fun _ _ hlt ↦ (t T hT).strictMono hlt) B hB).mp hWeak
  obtain ⟨a, ha⟩ := exists_eq_schubertCellColumns_of_normalized_support T hT B hB hSup
  let E := normalizedPieriPivotHomeomorph T hT s hs hLe hSep
  let M := E (a,z)
  have hNB : N * B = M.val := by
    rw [show N * B = B + pieriPivotGapMatrix s (t T hT) z from pieriPivotGapShear_mul_of_normalized _ _ _ _ hB, ha]
    rfl
  have hMR : M.val.mulVecLin.range = U.map (N * F).mulVecLin := by
    rw [← hNB, range_mulVecLin_mul, hRange, Matrix.mulVecLin_mul, Submodule.map_comp]
  have hOpen' := grassmannianPivotOpen_of_orderedMatrix T hT W (N*F) M.val M.property.1 hMR
  have hExactB := grassmannianOrderedPivotMatrix_eq_of_normalized_range T hT W (N*F) M.val M.property.1 hMR
  refine ⟨hOpen', hMR ▸ M.property.2, ?_⟩
  have hZ := normalizedPieriPivotHomeomorph_symm_snd T hT s hs hLe hSep M
  change (E.symm (E (a,z))).2 = _ at hZ
  rw [E.symm_apply_apply] at hZ
  change (fun u : PieriPivotGap s (t T hT) ↦ grassmannianOrderedPivotMatrix T hT W (N*F) u.val.2 u.val.1) = z
  rw [hExactB]
  exact hZ.symm

/-- Removing the recovered shear gives the smaller position at every
point of the weak larger pivot chart. -/
theorem lower_grassmannianPieriGap (hs : StrictMono s) (hLe : ∀ i, t T hT i ≤ s i)
    (hSep : ∀ i j, i < j → s i < t T hT j) (W : Gr n p) (F : Sq n) (hOpen : GrassmannianPivotOpen T W F)
    (h : CoordinateHeadSchubertIncidence (Finset.univ.image s) ((grassmannianCoordinatePlane W).map F.mulVecLin)) :
    let z := grassmannianPieriGapRead T hT s W F
    flagPosition ((grassmannianCoordinatePlane W).map
      ((1 - pieriPivotGapShearPart s (t T hT) z) * F).mulVecLin) (coordinateHead n) = T := by
  let U := grassmannianCoordinatePlane W
  let B := grassmannianOrderedPivotMatrix T hT W F
  let z := grassmannianPieriGapRead T hT s W F
  have hB := grassmannianOrderedPivotMatrix_pivot T hT W F hOpen
  have hRange := grassmannianOrderedPivotMatrix_range T hT W F hOpen
  let X : {B : Matrix (Fin n) (Fin p) ℂ // B.submatrix (t T hT) id = 1 ∧
      CoordinateHeadSchubertIncidence (Finset.univ.image s) B.mulVecLin.range} := ⟨B,hB,hRange.symm ▸ h⟩
  let E := normalizedPieriPivotHomeomorph T hT s hs hLe hSep
  let a := (E.symm X).1
  have hz : (E.symm X).2 = z := normalizedPieriPivotHomeomorph_symm_snd T hT s hs hLe hSep X
  let M := (schubertCellMatrix T a).submatrix id (T.orderIsoOfFin hT)
  have hM : M.submatrix (t T hT) id = 1 := by
    have hm := eval_schubertCellColumnPolynomial_pivot T hT id a
    rw [eval_schubertCellColumnPolynomial, Function.comp_id] at hm
    exact hm
  have hX : B = (1 + pieriPivotGapShearPart s (t T hT) z) * M := by
    have he := (congrArg Subtype.val (E.apply_symm_apply X)).symm
    rw [normalizedPieriPivotHomeomorph_apply_val] at he
    rw [hz] at he
    exact he.trans (pieriPivotGapShear_mul_of_normalized s _ z M hM).symm
  have hRestore : (1 - pieriPivotGapShearPart s (t T hT) z) * B = M := by
    rw [hX, ← Matrix.mul_assoc, (pieriPivotGapShear_inverse s (t T hT) (t T hT).strictMono hSep z).2, Matrix.one_mul]
  have hRestoredRange : U.map ((1 - pieriPivotGapShearPart s (t T hT) z) * F).mulVecLin = M.mulVecLin.range := by
    rw [Matrix.mulVecLin_mul, Submodule.map_comp, ← hRange, ← range_mulVecLin_mul, hRestore]
  change flagPosition (n := n) (U.map ((1 - pieriPivotGapShearPart s (t T hT) z) * F).mulVecLin) (coordinateHead n) = T
  rw [hRestoredRange]
  change flagPosition (n := n) ((schubertCellMatrix T a).submatrix id (T.orderIsoOfFin hT).toEquiv).mulVecLin.range
    (coordinateHead n) = T
  rw [range_mulVecLin_submatrix_id_colEquiv, flagPosition_range_schubertCellMatrix]

end QtSelection.LR.Horn
