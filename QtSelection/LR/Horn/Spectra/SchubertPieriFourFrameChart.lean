import QtSelection.LR.Horn.Spectra.SchubertPieriMultiFrameChart
import QtSelection.LR.Horn.Spectra.SchubertChevalleyRelativeCut

/-!
# Horizontal row incidence in a moving four-frame chart

The exact smaller polynomial parameters and the gap coordinates
parametrize the open four-frame incidence over their compatible frame
tuples and the single row intersection condition.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p d : ℕ}

private abbrev Frames (m n : ℕ) := Fin m × Fin n × Fin n → ℂ
private abbrev Gr (n p : ℕ) := GrassmannianSpace (EuclideanSpace ℂ (Fin n)) p
private abbrev Plane (n : ℕ) := Submodule ℂ (Fin n → ℂ)
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private theorem invertible_dropRow (y : Frames 4 n) (h : ∀ j, (parameterFrameMatrix y j).det ≠ 0) :
    ∀ j, (parameterFrameMatrix (chevalleyDropRowFrame y) j).det ≠ 0 := by
  intro j
  fin_cases j
  · exact h 0
  · exact h 1
  · exact h 3

private theorem exactHead_of_position (F : Square n) (hF : F.det ≠ 0) (W : Plane n)
    (T : Finset (Fin n)) (h : flagPosition (W.map F.mulVecLin) (coordinateHead n) = T) :
    ∀ a ≤ n, (T ∩ spectralPrefix n a).card ≤ Module.finrank ℂ ↥(W ⊓ (coordinateHead n a).comap F.mulVecLin) := by
  intro a ha
  rw [finrank_inf_comap_frame_of_det F hF, finrank_inf_eq_card_flagPosition_prefix _ _
    (monotone_coordinateHead n) finrank_coordinateHead a ha, h]

private theorem finrank_coordinatePlane (W : Gr n p) : Module.finrank ℂ (grassmannianCoordinatePlane W) = p :=
  ((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).finrank_map_eq W.val).trans W.property

variable (S₀ : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) (s : Fin p → Fin n)

private abbrev FrameInc := SchubertPieriMultiFrameIncidence S₀ K 1 s

/-- The larger weak incidence with its compatible four-frame tuple
and its single row-intersection condition. -/
abbrev SchubertPieriFourFrameIncidence (d : ℕ) :=
  {u : FrameInc S₀ K s × Frames 4 n //
    u.1.val.2 = chevalleyDropRowFrame u.2 ∧
    grassmannianCoordinatePlane u.1.val.1 ⊓
      (coordinateHead n (n-p+1-d)).comap (parameterFrameMatrix u.2 2).mulVecLin ≠ ⊥ ∧
    ∀ j, (parameterFrameMatrix u.2 j).det ≠ 0}

variable (L : Fin 4 → Finset (Fin n)) (hp : p ≤ n) (hp₀ : 0 < p) (R : SchubertLabel n p)
  (hR : R.val = rowShape d) (hRef : S₀ = terminalSchubertReference n p)
  (h0 : L 0 = K 0) (h1 : L 1 = Finset.univ.image s)
  (h2 : L 2 = schubertLabelSlots hp (schubertLabelDual hp R)) (h3 : L 3 = K 2)

private def pieriFourFrameToIncidence (u : SchubertPieriFourFrameIncidence S₀ K s d) :
    chevalleyRelativeOpen L (K 1) p := by
  let q := u.val.1
  let w := q.val.1
  let y := u.val.2
  let W := grassmannianCoordinatePlane w
  have hDet := u.property.2.2
  have hEq := u.property.1
  have hPos0 : flagPosition (W.map (parameterFrameMatrix y 0).mulVecLin) (coordinateHead n) = L 0 := by
    rw [← parameterFrameMatrix_chevalleyDropRowFrame_zero, ← hEq, h0]
    exact q.property.2.2.1 0 (by decide)
  have hPos3 : flagPosition (W.map (parameterFrameMatrix y 3).mulVecLin) (coordinateHead n) = L 3 := by
    rw [← parameterFrameMatrix_chevalleyDropRowFrame_two, ← hEq, h3]
    exact q.property.2.2.1 2 (by decide)
  have hWeak : CoordinateHeadSchubertIncidence (L 1) (W.map (parameterFrameMatrix y 1).mulVecLin) := by
    rw [← parameterFrameMatrix_chevalleyDropRowFrame_one, ← hEq, h1]
    exact q.property.2.2.2.1
  have hPivot : GrassmannianPivotOpen (K 1) w (parameterFrameMatrix y 1) := by
    rw [← parameterFrameMatrix_chevalleyDropRowFrame_one, ← hEq]
    exact q.property.2.2.2.2
  have hRow := (rowHeadIncidence_iff hp hp₀ R hR W (finrank_coordinatePlane w)
    (parameterFrameMatrix y 2) (hDet 2)).mpr u.property.2.1
  have hInc : (w,y) ∈ headFlagIncidenceSet L p := by
    intro j a ha
    fin_cases j
    · exact exactHead_of_position _ (hDet 0) W _ hPos0 a ha
    · change (L 1 ∩ spectralPrefix n a).card ≤ Module.finrank ℂ
        ↥(W ⊓ (coordinateHead n a).comap (parameterFrameMatrix y 1).mulVecLin)
      rw [finrank_inf_comap_frame_of_det _ (hDet 1)]
      exact hWeak a ha
    · change (L 2 ∩ spectralPrefix n a).card ≤ Module.finrank ℂ
        ↥(W ⊓ (coordinateHead n a).comap (parameterFrameMatrix y 2).mulVecLin)
      rw [h2]
      exact hRow a ha
    · exact exactHead_of_position _ (hDet 3) W _ hPos3 a ha
  exact ⟨⟨(w,y), hInc⟩, hDet, q.property.2.1.trans hRef, hPos0, hPos3, hPivot⟩

private def pieriFourFrameFromIncidence (u : chevalleyRelativeOpen L (K 1) p) :
    SchubertPieriFourFrameIncidence S₀ K s d := by
  let w := u.val.val.1
  let y := u.val.val.2
  let x := chevalleyDropRowFrame y
  let W := grassmannianCoordinatePlane w
  have hDet := u.property.1
  have hInc := u.val.property
  have hWeak : CoordinateHeadSchubertIncidence (Finset.univ.image s) (W.map (parameterFrameMatrix x 1).mulVecLin) := by
    intro a ha
    rw [parameterFrameMatrix_chevalleyDropRowFrame_one, ← finrank_inf_comap_frame_of_det _ (hDet 1), ← h1]
    exact hInc 1 a ha
  let q : FrameInc S₀ K s := ⟨(w,x), invertible_dropRow y hDet, u.property.2.1.trans hRef.symm, by
      intro j hj
      fin_cases j
      · exact u.property.2.2.1.trans h0
      · exact (hj rfl).elim
      · exact u.property.2.2.2.1.trans h3,
    hWeak, u.property.2.2.2.2⟩
  have hRow := (rowHeadIncidence_iff hp hp₀ R hR W (finrank_coordinatePlane w)
    (parameterFrameMatrix y 2) (hDet 2)).mp (fun a ha ↦ by rw [← h2]; exact hInc 2 a ha)
  exact ⟨(q,y), rfl, hRow, hDet⟩

/-- The compatible tuples in the moving horizontal chart are
homeomorphic to the actual open four-flag incidence. -/
def schubertPieriFourFrameIncidenceHomeomorph :
    SchubertPieriFourFrameIncidence S₀ K s d ≃ₜ chevalleyRelativeOpen L (K 1) p := by
  let f := pieriFourFrameToIncidence S₀ K s L hp hp₀ R hR hRef h0 h1 h2 h3
  let g := pieriFourFrameFromIncidence S₀ K s L hp hp₀ R hR hRef h0 h1 h2 h3
  have hLeft : Function.LeftInverse g f := by
    intro u
    have hFirst : (g (f u)).val.1 = u.val.1 := Subtype.ext (Prod.ext rfl u.property.1.symm)
    exact Subtype.ext (Prod.ext hFirst rfl)
  have hRight : Function.RightInverse g f := fun _ ↦ rfl
  have hForward : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hPlane : Continuous (fun u : SchubertPieriFourFrameIncidence S₀ K s d ↦ u.val.1.val.1) :=
      (continuous_fst.comp continuous_subtype_val).comp (continuous_fst.comp continuous_subtype_val)
    exact hPlane.prodMk (continuous_snd.comp continuous_subtype_val)
  have hBackward : Continuous g := by
    apply Continuous.subtype_mk
    have hBase : Continuous (fun u : chevalleyRelativeOpen L (K 1) p ↦ u.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hExt : Continuous (fun u ↦ (g u).val.1) :=
      ((continuous_fst.comp hBase).prodMk (continuous_chevalleyDropRowFrame.comp (continuous_snd.comp hBase))).subtype_mk _
    exact hExt.prodMk (continuous_snd.comp hBase)
  exact { toFun := f, invFun := g, left_inv := hLeft, right_inv := hRight,
          continuous_toFun := hForward, continuous_invFun := hBackward }

end QtSelection.LR.Horn
