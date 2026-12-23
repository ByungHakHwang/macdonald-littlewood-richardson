import QtSelection.LR.Horn.Spectra.SchubertChevalleyParameterChart
import QtSelection.LR.Horn.Spectra.SchubertChevalleyRelativeOpen
import QtSelection.LR.Horn.Spectra.SchubertChevalleyRowGauge
import QtSelection.LR.Horn.Spectra.SchubertChevalleyFiber
import QtSelection.LR.Horn.Spectra.LocalIncidenceChartTransfer

/-!
# The determinant cut in the local Chevalley frame chart

The analytic determinant equation and the weak row incidence define
homeomorphic open subspaces. The homeomorphism preserves the moving
four-frame tuple and the parametrized plane.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev Frames (m n : ℕ) := Fin m × Fin n × Fin n → ℂ
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Plane (n : ℕ) := Submodule ℂ (Fin n → ℂ)

/-- Forget the added row frame, retaining the two other inputs and the output. -/
def chevalleyDropRowFrame (y : Frames 4 n) : Frames 3 n :=
  fun u ↦ y ((![0,1,3] : Fin 3 → Fin 4) u.1, u.2.1, u.2.2)

private def chevalleyDropRowFrameLinearMap : Frames 4 n →L[ℂ] Frames 3 n :=
  ContinuousLinearMap.pi fun u ↦ ContinuousLinearMap.proj ((![0,1,3] : Fin 3 → Fin 4) u.1, u.2.1, u.2.2)

theorem analyticAt_chevalleyDropRowFrame (y : Frames 4 n) : AnalyticAt ℂ chevalleyDropRowFrame y :=
  chevalleyDropRowFrameLinearMap.analyticAt y

theorem continuous_chevalleyDropRowFrame : Continuous (chevalleyDropRowFrame (n := n)) :=
  chevalleyDropRowFrameLinearMap.continuous

@[simp] theorem chevalleyDropRowFrame_insertThird (x : Frames 3 n) (G : Square n) :
    chevalleyDropRowFrame (insertThirdIncidenceFrame x G) = x := by
  funext u
  obtain ⟨j,i,k⟩ := u
  fin_cases j <;> rfl

@[simp] theorem parameterFrameMatrix_chevalleyDropRowFrame_zero (y : Frames 4 n) :
    parameterFrameMatrix (chevalleyDropRowFrame y) 0 = parameterFrameMatrix y 0 := rfl

@[simp] theorem parameterFrameMatrix_chevalleyDropRowFrame_one (y : Frames 4 n) :
    parameterFrameMatrix (chevalleyDropRowFrame y) 1 = parameterFrameMatrix y 1 := rfl

@[simp] theorem parameterFrameMatrix_chevalleyDropRowFrame_two (y : Frames 4 n) :
    parameterFrameMatrix (chevalleyDropRowFrame y) 2 = parameterFrameMatrix y 3 := rfl

private theorem invertible_chevalleyDropRowFrame (y : Frames 4 n)
    (h : ∀ j, (parameterFrameMatrix y j).det ≠ 0) :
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

private abbrev InvertibleFourFrames (y : Frames 4 n) := ∀ j, (parameterFrameMatrix y j).det ≠ 0

variable (S₀ : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) {S : Finset (Fin n)}
  (d : SchubertAdjacentPivot (K 1) S p) (hS₀ : S₀.card = p) (hK : ∀ j, (K j).card = p)

private abbrev Params := SchubertFrameVariable S₀ K → ℂ
private abbrev ParamOpen := SchubertInvertibleParameters S₀ K
private abbrev ExtendedIncidence := SchubertAdjacentFrameIncidence S₀ K (1 : Fin 3) d

private abbrev ProjectionEquation := schubertChevalleyFrameEquation (schubertFrameParameterPolynomial S₀ K)
  (1 : Fin 3) (d.s d.pivot) (d.t d.pivot) chevalleyDropRowFrame

private abbrev RowEquation (R : Frames 4 n → Square n) :=
  schubertChevalleyRowEquation d.s (d.s d.pivot) (d.t d.pivot)
    (schubertFrameImageColumnPolynomial S₀ K hK 1) R

/-- The analytic section given by prescribing the three frames and the
one-row determinant. -/
abbrev schubertChevalleyCutSection (R : Frames 4 n → Square n) :=
  transverseSectionSet (ProjectionEquation S₀ K d) (RowEquation S₀ K d hK R) 0

private abbrev CutParam (R : Frames 4 n → Square n) :=
  {u : (ParamOpen S₀ K × ℂ) × Frames 4 n //
    ProjectionEquation S₀ K d ((u.1.1.val,u.1.2),u.2) = 0 ∧
    RowEquation S₀ K d hK R ((u.1.1.val,u.1.2),u.2) = 0 ∧ InvertibleFourFrames u.2}

private theorem param_invertible_of_equations (u : (Params S₀ K × ℂ) × Frames 4 n)
    (he : ProjectionEquation S₀ K d u = 0) (hdet : InvertibleFourFrames u.2) :
    ∀ j, (parameterFrameMatrix (schubertFrameProjection S₀ K u.1.1) j).det ≠ 0 := by
  have he' : schubertTransvectFrameTuple (1 : Fin 3) (d.s d.pivot) (d.t d.pivot) u.1.2
      (schubertFrameProjection S₀ K u.1.1) = chevalleyDropRowFrame u.2 := sub_eq_zero.mp he
  intro j
  have hd := invertible_chevalleyDropRowFrame u.2 hdet j
  rw [← he', det_parameterFrameMatrix_schubertTransvectFrameTuple _ _ _ _ d.lt_pivot.ne.symm] at hd
  exact hd

private def cutSectionHomeomorph (R : Frames 4 n → Square n) :
    {u : schubertChevalleyCutSection S₀ K d hK R // InvertibleFourFrames u.val.2} ≃ₜ CutParam S₀ K d hK R where
  toFun u := ⟨((⟨u.val.val.1.1, param_invertible_of_equations S₀ K d u.val.val u.val.property.1 u.property⟩,
      u.val.val.1.2), u.val.val.2), u.val.property.1, u.val.property.2, u.property⟩
  invFun u := ⟨⟨((u.val.1.1.val,u.val.1.2),u.val.2), u.property.1, u.property.2.1⟩, u.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h : Continuous (fun u : {u : schubertChevalleyCutSection S₀ K d hK R // InvertibleFourFrames u.val.2} ↦ u.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (((continuous_fst.comp continuous_fst |>.comp h).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_fst).comp h)).prodMk (continuous_snd.comp h)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have h : Continuous (fun u : CutParam S₀ K d hK R ↦ u.val) := continuous_subtype_val
    exact ((((continuous_subtype_val.comp continuous_fst).comp continuous_fst).comp h).prodMk
      ((continuous_snd.comp continuous_fst).comp h)).prodMk (continuous_snd.comp h)

private abbrev CutPlane :=
  {u : ExtendedIncidence S₀ K d × Frames 4 n // u.1.val.2 = chevalleyDropRowFrame u.2 ∧
    grassmannianCoordinatePlane u.1.val.1 ⊓
      (coordinateHead n (n-p)).comap (parameterFrameMatrix u.2 2).mulVecLin ≠ ⊥ ∧ InvertibleFourFrames u.2}

set_option maxHeartbeats 1500000 in
private def cutParameterHomeomorph (B₀ G₀ : Square n) (hB₀ : B₀.det ≠ 0) (hG₀ : G₀.det ≠ 0)
    (hSpec : (coordinateHead n (n-p)).comap G₀.mulVecLin = (flagCoordinateSubspace Sᶜ).comap B₀.mulVecLin) :
    let R (y : Frames 4 n) := schubertChevalleyRowGauge B₀ G₀ (parameterFrameMatrix y 1) (parameterFrameMatrix y 2)
    CutParam S₀ K d hK R ≃ₜ CutPlane S₀ K d := by
  dsimp only
  let R (y : Frames 4 n) := schubertChevalleyRowGauge B₀ G₀ (parameterFrameMatrix y 1) (parameterFrameMatrix y 2)
  let H := schubertChevalleyParameterHomeomorph S₀ K 1 d hS₀ hK
  let E := H.prodCongr (Homeomorph.refl (Frames 4 n))
  apply E.subtype
  intro u
  let w := H u.1
  let y := u.2
  let v := ((u.1.1.val,u.1.2),y)
  have hEq : ProjectionEquation S₀ K d v = 0 ↔ w.val.2 = chevalleyDropRowFrame y := by
    change _ - _ = 0 ↔ _
    rw [sub_eq_zero, schubertChevalleyParameterHomeomorph_frame S₀ K 1 d hS₀ hK]
  have hRow (hFrames : w.val.2 = chevalleyDropRowFrame y) (hInv : InvertibleFourFrames y) :
      RowEquation S₀ K d hK R v = 0 ↔ grassmannianCoordinatePlane w.val.1 ⊓
        (coordinateHead n (n-p)).comap (parameterFrameMatrix y 2).mulVecLin ≠ ⊥ := by
    let B := (schubertFrameImageColumnPolynomial S₀ K hK 1).map (MvPolynomial.eval u.1.1.val)
    let A := Matrix.transvection (d.s d.pivot) (d.t d.pivot) u.1.2 * B
    have hB : B.submatrix (d.t : Fin p → Fin n) id = 1 :=
      eval_schubertCellColumnPolynomial_pivot _ (hK 1) _ _
    have hA : A.submatrix (d.t : Fin p → Fin n) id = 1 :=
      (transvection_preserves_pivot_block d.s d.t d.pivot d.avoid_pivot B u.1.2).trans hB
    have hRangeB := range_eval_schubertFrameImageColumnPolynomial S₀ K hS₀ hK 1 u.1.1
    change B.mulVecLin.range = _ at hRangeB
    have hBase : B.mulVecLin.range = (grassmannianCoordinatePlane w.val.1).map
        (parameterFrameMatrix (schubertFrameProjection S₀ K u.1.1.val) 1).mulVecLin := hRangeB
    have hFrame : parameterFrameMatrix y 1 = Matrix.transvection (d.s d.pivot) (d.t d.pivot) u.1.2 *
        parameterFrameMatrix (schubertFrameProjection S₀ K u.1.1.val) 1 := by
      have h := congrArg (fun y' : Frames 3 n ↦ parameterFrameMatrix y' 1) hFrames
      rw [schubertChevalleyParameterHomeomorph_frame S₀ K 1 d hS₀ hK] at h
      -- Explicit arguments avoid a 32 s unification of the frame tuple.
      change parameterFrameMatrix (schubertTransvectFrameTuple (1 : Fin 3) (d.s d.pivot) (d.t d.pivot) u.1.2
        (schubertFrameProjection S₀ K u.1.1.val)) 1 = _ at h
      rw [parameterFrameMatrix_schubertTransvectFrameTuple_eq, parameterFrameMatrix_chevalleyDropRowFrame_one] at h
      exact h.symm
    have hRangeA : A.mulVecLin.range = (grassmannianCoordinatePlane w.val.1).map (parameterFrameMatrix y 1).mulVecLin := by
      rw [show A.mulVecLin.range = _ from range_mulVecLin_mul _ _, hBase, hFrame,
        Matrix.mulVecLin_mul, Submodule.map_comp]
    exact det_submatrix_schubertChevalleyRowGauge_eq_zero_iff B₀ G₀ (parameterFrameMatrix y 1)
      (parameterFrameMatrix y 2) hB₀ hG₀ (hInv 1) S hSpec d.s (image_orderEmbOfFin_univ S d.largeCard)
      d.t A hA (grassmannianCoordinatePlane w.val.1) hRangeA
  change (_ = 0 ∧ _ = 0 ∧ InvertibleFourFrames y) ↔
    (w.val.2 = chevalleyDropRowFrame y ∧ _ ≠ ⊥ ∧ InvertibleFourFrames y)
  exact ⟨fun h ↦ ⟨hEq.mp h.1, (hRow (hEq.mp h.1) h.2.2).mp h.2.1, h.2.2⟩,
    fun h ↦ ⟨hEq.mpr h.1, (hRow h.1 h.2.2).mpr h.2.1, h.2.2⟩⟩

private abbrev CutIncidence (L : Fin 4 → Finset (Fin n)) := chevalleyRelativeOpen L (K 1) p

private theorem finrank_grassmannianCoordinatePlane (W : GrassmannianSpace (EuclideanSpace ℂ (Fin n)) p) :
    Module.finrank ℂ (grassmannianCoordinatePlane W) = p :=
  ((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).finrank_map_eq W.val).trans W.property

private def cutPlaneToIncidence (L : Fin 4 → Finset (Fin n)) (hp : p ≤ n) (hp₀ : 0 < p)
    (R : SchubertLabel n p) (hR : R.val = rowShape 1) (hRef : S₀ = terminalSchubertReference n p)
    (h0 : L 0 = K 0) (h1 : L 1 = S) (h2 : L 2 = schubertLabelSlots hp (schubertLabelDual hp R)) (h3 : L 3 = K 2)
    (u : CutPlane S₀ K d) : CutIncidence (p := p) K L := by
  let q := u.val.1
  let w := q.val.1
  let y := u.val.2
  let W := grassmannianCoordinatePlane w
  have hDet : InvertibleFourFrames y := u.property.2.2
  have hEq : q.val.2 = chevalleyDropRowFrame y := u.property.1
  have hPos0 : flagPosition (W.map (parameterFrameMatrix y 0).mulVecLin) (coordinateHead n) = L 0 := by
    rw [← parameterFrameMatrix_chevalleyDropRowFrame_zero, ← hEq, h0]
    exact q.property.2.2.1 0 (by decide)
  have hPos3 : flagPosition (W.map (parameterFrameMatrix y 3).mulVecLin) (coordinateHead n) = L 3 := by
    rw [← parameterFrameMatrix_chevalleyDropRowFrame_two, ← hEq, h3]
    exact q.property.2.2.1 2 (by decide)
  have hWeak1 : CoordinateHeadSchubertIncidence (L 1) (W.map (parameterFrameMatrix y 1).mulVecLin) := by
    rw [← parameterFrameMatrix_chevalleyDropRowFrame_one, ← hEq, h1]
    exact q.property.2.2.2.1
  have hPivot : GrassmannianPivotOpen (K 1) w (parameterFrameMatrix y 1) := by
    rw [← parameterFrameMatrix_chevalleyDropRowFrame_one, ← hEq]
    exact q.property.2.2.2.2
  have hRow := (rowHeadIncidence_iff hp hp₀ R hR W (finrank_grassmannianCoordinatePlane w)
    (parameterFrameMatrix y 2) (hDet 2)).mpr (by simpa only [Nat.add_sub_cancel] using u.property.2.1)
  have hInc : (w,y) ∈ headFlagIncidenceSet L p := by
    intro j a ha
    fin_cases j
    · exact exactHead_of_position _ (hDet 0) W _ hPos0 a ha
    · change (L 1 ∩ spectralPrefix n a).card ≤ Module.finrank ℂ
        ↥(W ⊓ (coordinateHead n a).comap (parameterFrameMatrix y 1).mulVecLin)
      rw [finrank_inf_comap_frame_of_det _ (hDet 1)]
      exact hWeak1 a ha
    · change (L 2 ∩ spectralPrefix n a).card ≤ Module.finrank ℂ
        ↥(W ⊓ (coordinateHead n a).comap (parameterFrameMatrix y 2).mulVecLin)
      rw [h2]
      exact hRow a ha
    · exact exactHead_of_position _ (hDet 3) W _ hPos3 a ha
  exact ⟨⟨(w,y), hInc⟩, hDet, q.property.2.1.trans hRef, hPos0, hPos3, hPivot⟩

private def cutPlaneFromIncidence (L : Fin 4 → Finset (Fin n)) (hp : p ≤ n) (hp₀ : 0 < p)
    (R : SchubertLabel n p) (hR : R.val = rowShape 1) (hRef : S₀ = terminalSchubertReference n p)
    (h0 : L 0 = K 0) (h1 : L 1 = S) (h2 : L 2 = schubertLabelSlots hp (schubertLabelDual hp R)) (h3 : L 3 = K 2)
    (u : CutIncidence (p := p) K L) : CutPlane S₀ K d := by
  let w := u.val.val.1
  let y := u.val.val.2
  let x := chevalleyDropRowFrame y
  let W := grassmannianCoordinatePlane w
  have hDet : InvertibleFourFrames y := u.property.1
  have hInc := u.val.property
  have hWeak : CoordinateHeadSchubertIncidence S (W.map (parameterFrameMatrix x 1).mulVecLin) := by
    intro a ha
    rw [parameterFrameMatrix_chevalleyDropRowFrame_one, ← finrank_inf_comap_frame_of_det _ (hDet 1), ← h1]
    exact hInc 1 a ha
  let q : ExtendedIncidence S₀ K d := ⟨(w,x), invertible_chevalleyDropRowFrame y hDet,
    u.property.2.1.trans hRef.symm, by
      intro j hj
      fin_cases j
      · exact u.property.2.2.1.trans h0
      · exact (hj rfl).elim
      · exact u.property.2.2.2.1.trans h3,
    hWeak, u.property.2.2.2.2⟩
  have hRow := (rowHeadIncidence_iff hp hp₀ R hR W (finrank_grassmannianCoordinatePlane w)
    (parameterFrameMatrix y 2) (hDet 2)).mp (fun a ha ↦ by rw [← h2]; exact hInc 2 a ha)
  exact ⟨(q,y), rfl, by simpa only [Nat.add_sub_cancel] using hRow, hDet⟩

private def cutPlaneHomeomorph (L : Fin 4 → Finset (Fin n)) (hp : p ≤ n) (hp₀ : 0 < p)
    (R : SchubertLabel n p) (hR : R.val = rowShape 1) (hRef : S₀ = terminalSchubertReference n p)
    (h0 : L 0 = K 0) (h1 : L 1 = S) (h2 : L 2 = schubertLabelSlots hp (schubertLabelDual hp R)) (h3 : L 3 = K 2) :
    CutPlane S₀ K d ≃ₜ CutIncidence (p := p) K L := by
  let f := cutPlaneToIncidence S₀ K d L hp hp₀ R hR hRef h0 h1 h2 h3
  let g := cutPlaneFromIncidence S₀ K d L hp hp₀ R hR hRef h0 h1 h2 h3
  have hLeft : Function.LeftInverse g f := by
    intro u
    have hFirst : (g (f u)).val.1 = u.val.1 := Subtype.ext (Prod.ext rfl u.property.1.symm)
    exact Subtype.ext (Prod.ext hFirst rfl)
  have hRight : Function.RightInverse g f := fun _ ↦ rfl
  have hForward : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hPlane : Continuous (fun u : CutPlane S₀ K d ↦ u.val.1.val.1) :=
      (continuous_fst.comp continuous_subtype_val).comp (continuous_fst.comp continuous_subtype_val)
    exact hPlane.prodMk (continuous_snd.comp continuous_subtype_val)
  have hBackward : Continuous g := by
    apply Continuous.subtype_mk
    have hBase : Continuous (fun u : CutIncidence (p := p) K L ↦ u.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hExt : Continuous (fun u ↦ (g u).val.1) :=
      ((continuous_fst.comp hBase).prodMk (continuous_chevalleyDropRowFrame.comp (continuous_snd.comp hBase))).subtype_mk _
    exact hExt.prodMk (continuous_snd.comp hBase)
  exact { toFun := f, invFun := g, left_inv := hLeft, right_inv := hRight,
          continuous_toFun := hForward, continuous_invFun := hBackward }

/-- The determinant cut is homeomorphic to the open part of the actual
four-flag incidence singled out by the smaller pivots. -/
def schubertChevalleyRelativeCutHomeomorph (L : Fin 4 → Finset (Fin n)) (hp : p ≤ n) (hp₀ : 0 < p)
    (R : SchubertLabel n p) (hR : R.val = rowShape 1) (hRef : S₀ = terminalSchubertReference n p)
    (h0 : L 0 = K 0) (h1 : L 1 = S) (h2 : L 2 = schubertLabelSlots hp (schubertLabelDual hp R)) (h3 : L 3 = K 2)
    (B₀ G₀ : Square n) (hB₀ : B₀.det ≠ 0) (hG₀ : G₀.det ≠ 0)
    (hSpec : (coordinateHead n (n-p)).comap G₀.mulVecLin = (flagCoordinateSubspace Sᶜ).comap B₀.mulVecLin) :
    let Rg (y : Frames 4 n) := schubertChevalleyRowGauge B₀ G₀ (parameterFrameMatrix y 1) (parameterFrameMatrix y 2)
    {u : schubertChevalleyCutSection S₀ K d hK Rg // InvertibleFourFrames u.val.2} ≃ₜ chevalleyRelativeOpen L (K 1) p :=
  (cutSectionHomeomorph S₀ K d hK _).trans ((cutParameterHomeomorph S₀ K d hS₀ hK B₀ G₀ hB₀ hG₀ hSpec).trans
    (cutPlaneHomeomorph S₀ K d L hp hp₀ R hR hRef h0 h1 h2 h3))

/-- A regular central cover gives a local inverse of the four-flag
incidence projection at the corresponding Chevalley specialization. -/
theorem exists_openPartialHomeomorph_chevalleyRelativeCut
    (d : SchubertAdjacentPivot (K 1) S p) (hS₀ : S₀.card = p) (hK : ∀ j, (K j).card = p)
    (L : Fin 4 → Finset (Fin n)) (hp : p ≤ n) (hp₀ : 0 < p)
    (R : SchubertLabel n p) (hR : R.val = rowShape 1) (hRef : S₀ = terminalSchubertReference n p)
    (h0 : L 0 = K 0) (h1 : L 1 = S) (h2 : L 2 = schubertLabelSlots hp (schubertLabelDual hp R)) (h3 : L 3 = K 2)
    (w : headFlagIncidenceSet L p) (hInv : InvertibleFourFrames w.val.2)
    (hSpec : (coordinateHead n (n-p)).comap (parameterFrameMatrix w.val.2 2).mulVecLin =
      (flagCoordinateSubspace Sᶜ).comap (parameterFrameMatrix w.val.2 1).mulVecLin)
    (hAtRef : flagPosition (grassmannianCoordinatePlane w.val.1) (coordinateHead n) = S₀)
    (hExact : ∀ j, flagPosition ((grassmannianCoordinatePlane w.val.1).map
      (parameterFrameMatrix (chevalleyDropRowFrame w.val.2) j).mulVecLin) (coordinateHead n) = K j)
    (hStrict : ∀ u : Params S₀ K, schubertFrameProjection S₀ K u = chevalleyDropRowFrame w.val.2 →
      ∃ D : Params S₀ K ≃L[ℂ] Frames 3 n,
        HasStrictFDerivAt (schubertFrameProjection S₀ K) (D : Params S₀ K →L[ℂ] Frames 3 n) u) :
    ∃ V : OpenPartialHomeomorph (headFlagIncidenceSet L p) (Frames 4 n),
      w ∈ V.source ∧ EqOn V (fun z : headFlagIncidenceSet L p ↦ z.val.2) V.source := by
  let y₀ := w.val.2
  let x₀ := chevalleyDropRowFrame y₀
  let B₀ := parameterFrameMatrix y₀ 1
  let G₀ := parameterFrameMatrix y₀ 2
  let Rg (y : Frames 4 n) := schubertChevalleyRowGauge B₀ G₀ (parameterFrameMatrix y 1) (parameterFrameMatrix y 2)
  let H := schubertExactIncidenceHomeomorph S₀ K hS₀ (fun k ↦ (hK k).trans hS₀.symm)
  let w' : SchubertExactIncidence S₀ K p := ⟨(w.val.1,x₀), invertible_chevalleyDropRowFrame y₀ hInv, hAtRef, hExact⟩
  let a := H.symm w'
  have ha : schubertFrameProjection S₀ K a.val = x₀ :=
    (schubertExactIncidenceHomeomorph_frame S₀ K hS₀ _ a).symm.trans
      (congrArg (fun e : SchubertExactIncidence S₀ K p ↦ e.val.2) (H.apply_symm_apply w'))
  obtain ⟨D, hD⟩ := hStrict a.val ha
  have hGauge : Rg y₀ = 1 := schubertChevalleyRowGauge_central B₀ G₀ (hInv 1) (hInv 2)
  have hAn (i j : Fin n) : AnalyticAt ℂ (fun y ↦ Rg y i j) y₀ :=
    analyticAt_schubertChevalleyRowGauge B₀ G₀ (fun y : Frames 4 n ↦ parameterFrameMatrix y 1)
      (fun y : Frames 4 n ↦ parameterFrameMatrix y 2) y₀
      (fun u v ↦ (ContinuousLinearMap.proj (1,u,v) : Frames 4 n →L[ℂ] ℂ).analyticAt y₀)
      (fun u v ↦ (ContinuousLinearMap.proj (2,u,v) : Frames 4 n →L[ℂ] ℂ).analyticAt y₀) i j
  let B := schubertFrameImageColumnPolynomial S₀ K hK 1
  have hPivot (u : Params S₀ K) : (B.map (MvPolynomial.eval u)).submatrix d.t id = 1 :=
    eval_schubertCellColumnPolynomial_pivot (K 1) (hK 1) _ u
  have hZero (u : Params S₀ K) : MvPolynomial.eval u (B (d.s d.pivot) d.pivot) = 0 :=
    eval_schubertCellColumnPolynomial_above (K 1) (hK 1) _ u d.pivot (d.s d.pivot) d.lt_pivot
  obtain ⟨U, ⟨u, hu, huU⟩, hU⟩ := exists_openPartialHomeomorph_schubertChevalleySection
    d.s d.t d.pivot d.unchanged d.avoid_pivot (schubertFrameParameterPolynomial S₀ K) (1 : Fin 3)
    B Rg y₀ hGauge hAn hPivot hZero chevalleyDropRowFrame (analyticAt_chevalleyDropRowFrame y₀) a.val D ha.symm hD
  let Cut := schubertChevalleyCutSection S₀ K d hK Rg
  let A : Set Cut := {q | InvertibleFourFrames q.val.2}
  have hUOpen : IsOpen A := (isOpen_invertible_parameterFrames (n := n) (ρ := Fin 4)).preimage
    (continuous_snd.comp continuous_subtype_val)
  have hy : u.val.2 = y₀ := congrArg Prod.snd hu
  have hu' : u ∈ A := by
    change InvertibleFourFrames u.val.2
    rw [hy]
    exact hInv
  let z : A := ⟨u, hu'⟩
  let E := schubertChevalleyRelativeCutHomeomorph S₀ K d hS₀ hK L hp hp₀ R hR hRef h0 h1 h2 h3
    B₀ G₀ (hInv 1) (hInv 2) hSpec
  have hE : (E z).val = w := by
    apply Subtype.ext
    have hParam : (cutSectionHomeomorph S₀ K d hK Rg z).val.1.1 = a :=
      Subtype.ext (congrArg (fun q : (Params S₀ K × ℂ) × Frames 4 n ↦ q.1.1) hu)
    have hW : (E z).val.val.1 = w.val.1 := by
      change (H (cutSectionHomeomorph S₀ K d hK Rg z).val.1.1).val.1 = _
      rw [hParam, H.apply_symm_apply]
    exact Prod.ext hW hy
  obtain ⟨V, hV, hEq⟩ := exists_openPartialHomeomorph_of_open_subtype_homeomorph hUOpen
    (isOpen_chevalleyRelativeOpen L (K 1) hp) E (fun q : Cut ↦ q.val.2)
    (fun q : headFlagIncidenceSet L p ↦ q.val.2) (fun _ ↦ rfl) z U huU (fun q _ ↦ congrFun hU q)
  exact ⟨V, hE ▸ hV, hEq⟩

end QtSelection.LR.Horn
