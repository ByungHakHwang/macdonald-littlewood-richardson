import QtSelection.LR.Horn.Spectra.SchubertPieriHardStageTopology
import QtSelection.LR.Horn.Spectra.SchubertPieriHardStageInversion

/-!
# Geometric transport of the hard-stage residual chart

On the open upper block, the hard gap residual cuts out the actual
supported row intersection. Its polynomial local inverse transfers to
the moving stage on the corresponding open pivot chart.
-/

noncomputable section

open Filter Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p m : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ
private abbrev Base (n : ℕ) := Frames n × ℂ

variable (S₀ : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) (hS₀ : S₀.card = p)
  (hK : ∀ i, (K i).card = p) (a b : Fin p → Fin n) (j : Fin p) (O : Finset (Fin n)) (l : ℕ)
  (e : Fin m ⊕ Fin 1 ≃ Fin (j.val+1)) (c : Fin m ⊕ Unit ≃ Fin (j.val+1))

private abbrev s := fun i ↦ (b i).rev
private abbrev t := (K 1).orderEmbOfFin (hK 1)
private abbrev Params := SchubertFrameVariable S₀ K → ℂ
private abbrev Gaps := PieriPivotGap (s b) (t K hK) → ℂ
private abbrev Raw := (Params S₀ K × Gaps K hK b) × Base n
private abbrev P := SchubertInvertibleParameters S₀ K × Gaps K hK b
private abbrev Supported := ((Finset.univ.image a) ∪ O)ᶜ
private abbrev Multi := SchubertPieriMultiFrameIncidence S₀ K (1 : Fin 3) (s b)
private abbrev Normalized := SchubertPieriHardStageNormalizedIncidence S₀ K a b j O l
private abbrev MatrixAt := schubertPieriHardStageMatrix S₀ K hK a b j O l e c
private abbrev Block (x : Raw S₀ K hK b) := ((MatrixAt S₀ K hK a b j O l e c x).toBlocks₁₁).det ≠ 0
private abbrev Cut := SchubertPieriHardStageAnalyticIncidence S₀ K hK a b j O l e c
private abbrev CutOpen : Set (Cut S₀ K hK a b j O l e c) :=
  {x | (∀ i, (parameterFrameMatrix x.val.2.1 i).det ≠ 0) ∧ Block S₀ K hK a b j O l e c x.val}

variable (hs : StrictMono (s b)) (hLe : ∀ i, t K hK i ≤ s b i) (hSep : ∀ i k, i < k → s b i < t K hK k)

private abbrev H := schubertPieriMultiFrameParameterHomeomorph S₀ K 1 (hK 1) (s b) hs hLe hSep hS₀
  (fun i ↦ (hK i).trans hS₀.symm)

private theorem hardStageFrameProjection_eq_multiply (q : Params S₀ K × Gaps K hK b) :
    schubertPieriGapFrameProjection (schubertFrameParameterPolynomial S₀ K) 1 (s b) (t K hK) q =
      schubertMultiplyFrameTuple 1 (1 + pieriPivotGapShearPart (s b) (t K hK) q.2)
        (schubertFrameProjection S₀ K q.1) := by
  funext i
  by_cases hi : i.1 = 1
  · simp only [schubertMultiplyFrameTuple,schubertPieriGapFrameProjection,ite_eq_left hi]
    rfl
  · simp only [schubertMultiplyFrameTuple,schubertPieriGapFrameProjection,ite_eq_right hi]
    rfl

private theorem hardStageFrameParameters_invertible (x : Raw S₀ K hK b)
    (hEq : schubertPieriGapFrameProjection (schubertFrameParameterPolynomial S₀ K) 1 (s b) (t K hK) x.1 - x.2.1 = 0)
    (hInv : ∀ i, (parameterFrameMatrix x.2.1 i).det ≠ 0) :
    ∀ i, (parameterFrameMatrix (schubertFrameProjection S₀ K x.1.1) i).det ≠ 0 := by
  let N := 1 + pieriPivotGapShearPart (s b) (t K hK) x.1.2
  have h := sub_eq_zero.mp hEq
  rw [hardStageFrameProjection_eq_multiply S₀ K hK b] at h
  intro i
  have hD := hInv i
  rw [← h] at hD
  by_cases hi : i = 1
  · subst i
    change (parameterFrameMatrix (schubertMultiplyFrameTuple 1 N _) 1).det ≠ 0 at hD
    rw [parameterFrameMatrix_schubertMultiplyFrameTuple_eq,Matrix.det_mul] at hD
    exact (mul_ne_zero_iff.mp hD).2
  · rw [parameterFrameMatrix_schubertMultiplyFrameTuple_ne _ _ hi] at hD
    exact hD

private def rawHardStage (w : Normalized S₀ K a b j O l) : Raw S₀ K hK b :=
  let q := (H S₀ K hS₀ hK b hs hLe hSep).symm w.val.1
  ((q.1.val,q.2),(w.val.1.val.2,w.val.2))

private abbrev BranchOpen : Set (Normalized S₀ K a b j O l) :=
  {w | Block S₀ K hK a b j O l e c (rawHardStage S₀ K hS₀ hK a b j O l hs hLe hSep w)}

private theorem continuous_rawHardStage : Continuous (rawHardStage S₀ K hS₀ hK a b j O l hs hLe hSep) := by
  have hW : Continuous (fun w : Normalized S₀ K a b j O l ↦ w.val) := continuous_subtype_val
  let E := H S₀ K hS₀ hK b hs hLe hSep
  have hParam := E.symm.continuous.comp (continuous_fst.comp hW)
  exact ((continuous_subtype_val.comp (continuous_fst.comp hParam)).prodMk (continuous_snd.comp hParam)).prodMk
    ((continuous_snd.comp (continuous_subtype_val.comp (continuous_fst.comp hW))).prodMk (continuous_snd.comp hW))

private theorem isOpen_hardStageBlock : IsOpen {x : Raw S₀ K hK b | Block S₀ K hK a b j O l e c x} := by
  have h : Continuous (fun x : Raw S₀ K hK b ↦ (MatrixAt S₀ K hK a b j O l e c x).toBlocks₁₁.det) :=
    continuous_iff_continuousAt.mpr (fun x ↦ (analyticAt_pieriRowCutPivotDet _ x
      (analyticAt_schubertPieriHardStageMatrix_entry S₀ K hK a b j O l e c x)).continuousAt)
  exact isOpen_ne.preimage h

private theorem hardStageResidual_eq_zero_iff_meet
    (ha : StrictAnti a) (hb : StrictAnti b) (hLater : ∀ i, j < i → t K hK i = (b i).rev)
    (hBefore : ∀ i < j, b i = a i) (hShift : a j < b j)
    (q : P S₀ K hK b) (u : ℂ)
    (hBlock : Block S₀ K hK a b j O l e c ((q.1.val,q.2),((H S₀ K hS₀ hK b hs hLe hSep q).val.2,u))) :
    let w := H S₀ K hS₀ hK b hs hLe hSep q
    schubertPieriHardStageResidual S₀ K hK a b j O l e c ((q.1.val,q.2),(w.val.2,u)) = 0 ↔
      (((grassmannianCoordinatePlane w.val.1).map (parameterFrameMatrix w.val.2 1).mulVecLin).map
        (pieriReverseRead n)) ⊓ coordinatePieriSection (Supported a O)
          (pieriCoordinateCut (Supported a O) (b j).val) l u ≠ ⊥ := by
  dsimp only
  let A := schubertPieriShiftedColumns S₀ K hK (s b) (q.1.val,q.2)
  let B := (schubertFrameImageColumnPolynomial S₀ K hK 1).map (MvPolynomial.eval q.1.val)
  let N := 1 + pieriPivotGapShearPart (s b) (t K hK) q.2
  let w := H S₀ K hS₀ hK b hs hLe hSep q
  let W := grassmannianCoordinatePlane w.val.1
  let M := pieriStageSquareMatrix j c (Supported a O) b l u e A
  have hNormB : B.submatrix (t K hK) id = 1 := eval_schubertCellColumnPolynomial_pivot (K 1) (hK 1) _ _
  have hEq : A = N * B := (pieriPivotGapShear_mul_of_normalized (s b) (t K hK) q.2 B hNormB).symm
  obtain ⟨hNorm,hSupp⟩ := schubertPieriHardStageColumns_normalized S₀ K hK b hs hLe hSep (q.1.val,q.2)
  have hFrame : parameterFrameMatrix w.val.2 1 = N * parameterFrameMatrix (schubertFrameProjection S₀ K q.1.val) 1 := by
    change parameterFrameMatrix (H S₀ K hS₀ hK b hs hLe hSep q).val.2 1 = _
    rw [schubertPieriMultiFrameParameterHomeomorph_frame,hardStageFrameProjection_eq_multiply,
      parameterFrameMatrix_schubertMultiplyFrameTuple_eq]
  have hBase := range_eval_schubertFrameImageColumnPolynomial S₀ K hS₀ hK 1 q.1
  change B.mulVecLin.range = W.map (parameterFrameMatrix (schubertFrameProjection S₀ K q.1.val) 1).mulVecLin at hBase
  have hRange : A.mulVecLin.range = W.map (parameterFrameMatrix w.val.2 1).mulVecLin := by
    rw [hEq,range_mulVecLin_mul N B,hBase,hFrame,Matrix.mulVecLin_mul,Submodule.map_comp]
  have hMeet := pieriStageMeet_iff_rowResidual_and_additionalRead j c a b ha hb hBefore hShift O l u e
    (t K hK) hLater A hNorm hSupp hBlock
  dsimp only at hMeet
  change (pieriRowCutResidual M 0,pieriStageAdditionalRead j c O A (pieriRowCutPolynomialKernelVector M)) = 0 ↔ _
  rw [← hRange,hMeet]
  constructor
  · intro he
    refine ⟨?_,congrArg Prod.snd he⟩
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact congrArg Prod.fst he
  · rintro ⟨h₀,h₁⟩
    exact Prod.ext (congrFun h₀ 0) h₁

variable (ha : StrictAnti a) (hb : StrictAnti b) (hLater : ∀ i, j < i → t K hK i = (b i).rev)
  (hBefore : ∀ i < j, b i = a i) (hShift : a j < b j)

private def hardStageNormalizedHomeomorph :
    CutOpen S₀ K hK a b j O l e c ≃ₜ BranchOpen S₀ K hS₀ hK a b j O l e c hs hLe hSep := by
  let E := H S₀ K hS₀ hK b hs hLe hSep
  let X := CutOpen S₀ K hK a b j O l e c
  let Y := BranchOpen S₀ K hS₀ hK a b j O l e c hs hLe hSep
  let q (x : X) : P S₀ K hK b :=
    (⟨x.val.val.1.1,hardStageFrameParameters_invertible S₀ K hK b x.val.val x.val.property.1 x.property.1⟩,x.val.val.1.2)
  have hFrame (x : X) : (E (q x)).val.2 = x.val.val.2.1 := by
    rw [show E = H S₀ K hS₀ hK b hs hLe hSep from rfl,schubertPieriMultiFrameParameterHomeomorph_frame]
    exact sub_eq_zero.mp x.val.property.1
  let r := rawHardStage S₀ K hS₀ hK a b j O l hs hLe hSep
  let z (x : X) : Normalized S₀ K a b j O l := by
    have hBlock : Block S₀ K hK a b j O l e c (((q x).1.val,(q x).2),((E (q x)).val.2,x.val.val.2.2)) := by
      rw [hFrame]
      exact x.property.2
    refine ⟨(E (q x),x.val.val.2.2),(hardStageResidual_eq_zero_iff_meet S₀ K hS₀ hK a b j O l e c
      hs hLe hSep ha hb hLater hBefore hShift (q x) x.val.val.2.2 hBlock).mp ?_⟩
    rw [hFrame]
    exact x.val.property.2
  have hRaw (x : X) : r (z x) = x.val.val := by
    change (((E.symm (E (q x))).1.val,(E.symm (E (q x))).2),((E (q x)).val.2,x.val.val.2.2)) = _
    simp only [E.symm_apply_apply,hFrame,q]
  let f (x : X) : Y := ⟨z x,by
    change Block S₀ K hK a b j O l e c (r (z x))
    rw [hRaw x]
    exact x.property.2⟩
  let g (w : Y) : X := by
    let q := E.symm w.val.val.1
    have hW : E q = w.val.val.1 := E.apply_symm_apply _
    have hEq := (schubertPieriMultiFrameParameterHomeomorph_frame S₀ K 1 (hK 1) (s b) hs hLe hSep hS₀
      (fun i ↦ (hK i).trans hS₀.symm) q).symm.trans (congrArg (fun u : Multi S₀ K b ↦ u.val.2) hW)
    have hBlock : Block S₀ K hK a b j O l e c ((q.1.val,q.2),((E q).val.2,w.val.val.2)) := by
      rw [hW]
      exact w.property
    have hMeet := hardStageResidual_eq_zero_iff_meet S₀ K hS₀ hK a b j O l e c hs hLe hSep
      ha hb hLater hBefore hShift q w.val.val.2 hBlock
    dsimp only at hMeet
    rw [hW] at hMeet
    exact ⟨⟨r w.val,sub_eq_zero.mpr hEq,hMeet.mpr w.val.property⟩,w.val.val.1.property.1,w.property⟩
  have hLeft : Function.LeftInverse g f := fun x ↦ Subtype.ext (Subtype.ext (hRaw x))
  have hRight : Function.RightInverse g f := by
    intro w
    apply Subtype.ext
    apply Subtype.ext
    have hq : q (g w) = E.symm w.val.val.1 := Prod.ext (Subtype.ext rfl) rfl
    change (E (q (g w)),w.val.val.2) = _
    rw [hq,E.apply_symm_apply]
  have hF : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hRaw : Continuous (fun x : X ↦ x.val.val) := continuous_subtype_val.comp continuous_subtype_val
    have hQ : Continuous q :=
      (((continuous_fst.comp continuous_fst).comp hRaw).subtype_mk _).prodMk
        ((continuous_snd.comp continuous_fst).comp hRaw)
    exact (E.continuous.comp hQ).prodMk ((continuous_snd.comp continuous_snd).comp hRaw)
  have hG : Continuous g := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_rawHardStage S₀ K hS₀ hK a b j O l hs hLe hSep).comp continuous_subtype_val
  exact ⟨⟨f,g,hLeft,hRight⟩,hF,hG⟩

private theorem hardStageNormalizedHomeomorph_base (x : CutOpen S₀ K hK a b j O l e c) :
    let z := hardStageNormalizedHomeomorph S₀ K hS₀ hK a b j O l e c hs hLe hSep ha hb hLater hBefore hShift x
    (z.val.val.1.val.2,z.val.val.2) = x.val.val.2 := by
  dsimp only
  apply Prod.ext
  · change (H S₀ K hS₀ hK b hs hLe hSep _).val.2 = _
    rw [schubertPieriMultiFrameParameterHomeomorph_frame]
    exact sub_eq_zero.mp x.val.property.1
  · rfl

private theorem hardStageNormalizedHomeomorph_plane (x : CutOpen S₀ K hK a b j O l e c) :
    let A := hardStageNormalizedHomeomorph S₀ K hS₀ hK a b j O l e c hs hLe hSep ha hb hLater hBefore hShift
    let z : SchubertInvertibleParameters S₀ K :=
      ⟨x.val.val.1.1,hardStageFrameParameters_invertible S₀ K hK b x.val.val x.val.property.1 x.property.1⟩
    (A x).val.val.1.val.1 =
      (schubertExactIncidenceHomeomorph S₀ K hS₀ (fun i ↦ (hK i).trans hS₀.symm) z).val.1 := rfl

include hS₀ hs hLe hSep ha hb hLater hBefore hShift in
/-- At an exact hard successor the actual moving stage projection has
a local inverse whenever the ordinary exact frame projection is regular. -/
theorem exists_openPartialHomeomorph_at_schubertPieriHardStage
    (L : Fin 3 → Finset (Fin n)) (hp : p ≤ n)
    (hRef : S₀ = terminalSchubertReference n p) (h0 : L 0 = K 0)
    (h1 : L 1 = Finset.univ.image (s b)) (h2 : L 2 = K 2)
    (hSurvive : b j ∈ Supported a O) (hCut : pieriCoordinateCut (Supported a O) (b j).val < l)
    (hl : l ≤ (Supported a O).card)
    (k : Fin (j.val+1)) (hc : c (.inr ()) = k) (hAlign : ∀ i, e (.inl i) = c (.inl i))
    (hUnchanged : ∀ i, i ≠ pieriTerminalPrefix j k → t K hK i = (b i).rev)
    (E : Unit ⊕ O ≃ PieriPivotGap (s b) (t K hK))
    (hE₀ : (E (.inl ())).val = (pieriTerminalPrefix j k,(b (pieriTerminalPrefix j k)).rev))
    (hE₁ : ∀ r : O, (E (.inr r)).val = (pieriTerminalPrefix j k,r.val.rev))
    (w : schubertPieriStageIncidenceSet L p a b j O l) (hw₀ : w.val.2.2 = 0)
    (hInv : ∀ i, (parameterFrameMatrix w.val.2.1 i).det ≠ 0)
    (hAt : flagPosition (grassmannianCoordinatePlane w.val.1) (coordinateHead n) = S₀)
    (hExact : ∀ i, flagPosition ((grassmannianCoordinatePlane w.val.1).map
      (parameterFrameMatrix w.val.2.1 i).mulVecLin) (coordinateHead n) = K i)
    (hRegular : ∀ x : SchubertFrameVariable S₀ K → ℂ, schubertFrameProjection S₀ K x = w.val.2.1 →
      ∃ D : (SchubertFrameVariable S₀ K → ℂ) ≃L[ℂ] Frames n,
        HasStrictFDerivAt (schubertFrameProjection S₀ K)
          (D : (SchubertFrameVariable S₀ K → ℂ) →L[ℂ] Frames n) x) :
    ∃ U : OpenPartialHomeomorph (schubertPieriStageIncidenceSet L p a b j O l) (Base n),
      w ∈ U.source ∧ EqOn U (fun z : schubertPieriStageIncidenceSet L p a b j O l ↦ z.val.2) U.source := by
  let y := w.val.2.1
  let H₀ := schubertExactIncidenceHomeomorph S₀ K hS₀ (fun i ↦ (hK i).trans hS₀.symm)
  let I : SchubertExactIncidence S₀ K p := ⟨(w.val.1,y),hInv,hAt,hExact⟩
  let x := H₀.symm I
  have hx : schubertFrameProjection S₀ K x.val = y :=
    congrArg (fun v : SchubertExactIncidence S₀ K p ↦ v.val.2) (H₀.apply_symm_apply I)
  obtain ⟨D,hD⟩ := hRegular x.val hx
  obtain ⟨U,⟨z,hz,hzU⟩,hU⟩ := exists_openPartialHomeomorph_schubertPieriHardStageAnalyticIncidence
    S₀ K hK a b j O l e c hb hLe hSep hSurvive hCut hl k hc hAlign hUnchanged E hE₀ hE₁ x.val y hx D hD
  let S := CutOpen S₀ K hK a b j O l e c
  let T := BranchOpen S₀ K hS₀ hK a b j O l e c hs hLe hSep
  let A := hardStageNormalizedHomeomorph S₀ K hS₀ hK a b j O l e c hs hLe hSep ha hb hLater hBefore hShift
  have hB := isOpen_hardStageBlock S₀ K hK a b j O l e c
  have hOpenS : IsOpen S := by
    have hInvOpen := (isOpen_invertible_parameterFrames (n := n) (ρ := Fin 3)).preimage
      ((continuous_fst.comp continuous_snd).comp (continuous_subtype_val : Continuous (Subtype.val : Cut S₀ K hK a b j O l e c → _)))
    exact hInvOpen.inter (hB.preimage continuous_subtype_val)
  have hOpenT : IsOpen T := hB.preimage (continuous_rawHardStage S₀ K hS₀ hK a b j O l hs hLe hSep)
  have hBlock : Block S₀ K hK a b j O l e c z.val := by
    rw [hz]
    let B := schubertPieriShiftedColumns S₀ K hK (s b) (x.val,0)
    have hNorm : B.submatrix (t K hK) id = 1 :=
      (schubertPieriHardStageColumns_normalized S₀ K hK b hs hLe hSep (x.val,0)).1
    have hCenter := pieriStageGraphCenter a b hb j O l hSurvive hCut hl k e c hc hAlign
      (t K hK) hUnchanged B hNorm
    dsimp only at hCenter
    change (pieriStageSquareMatrix j c (Supported a O) b l 0 e B).toBlocks₁₁.det ≠ 0
    rw [hCenter.1,Matrix.det_one]
    exact one_ne_zero
  let z₀ : S := ⟨z,⟨fun i ↦ by rw [hz]; exact hInv i,hBlock⟩⟩
  let g (v : Normalized S₀ K a b j O l) : Base n := (v.val.1.val.2,v.val.2)
  obtain ⟨V,hV,hVe⟩ := exists_openPartialHomeomorph_of_open_subtype_homeomorph hOpenS hOpenT A
    (fun v ↦ v.val.2) g (hardStageNormalizedHomeomorph_base S₀ K hS₀ hK a b j O l e c hs hLe hSep
      ha hb hLater hBefore hShift) z₀ U hzU (fun v _ ↦ congrFun hU v)
  let POpen := SchubertPieriStageOpen L (K 1) a b j O l
  have hOpen : IsOpen POpen := (isOpen_schubertPieriStageRelativeOpen L (K 1) hp).preimage
    (continuous_schubertPieriStageForgetPencil L a b j O l)
  let PChart := schubertPieriHardStageOpenHomeomorph S₀ K L a b j O l hRef h0 h1 h2
  obtain ⟨W,hW,hWE⟩ := exists_openPartialHomeomorph_of_open_subtype_homeomorph isOpen_univ hOpen
    ((Homeomorph.Set.univ _).trans PChart) g (fun z ↦ z.val.2) (fun _ ↦ rfl)
    ⟨(A z₀).val,mem_univ _⟩ V hV hVe
  have hPt : (PChart (A z₀).val).val = w := by
    apply Subtype.ext
    rw [schubertPieriHardStageOpenHomeomorph_apply_val]
    have hBase := hardStageNormalizedHomeomorph_base S₀ K hS₀ hK a b j O l e c hs hLe hSep ha hb hLater hBefore hShift z₀
    change g (A z₀).val = z.val.2 at hBase
    rw [hz] at hBase
    have hBaseW : g (A z₀).val = w.val.2 :=
      hBase.trans (show (y,0) = w.val.2 from Prod.ext rfl hw₀.symm)
    refine Prod.ext ?_ hBaseW
    let u : SchubertInvertibleParameters S₀ K :=
      ⟨z.val.1.1,hardStageFrameParameters_invertible S₀ K hK b z.val z.property.1 z₀.property.1⟩
    have hu : u = x := Subtype.ext (congrArg (fun v : Raw S₀ K hK b ↦ v.1.1) hz)
    have hPlane : (A z₀).val.val.1.val.1 = (H₀ u).val.1 :=
      hardStageNormalizedHomeomorph_plane S₀ K hS₀ hK a b j O l e c hs hLe hSep ha hb hLater hBefore hShift z₀
    exact hPlane.trans ((congrArg (fun v : SchubertInvertibleParameters S₀ K ↦ (H₀ v).val.1) hu).trans
      (congrArg (fun v : SchubertExactIncidence S₀ K p ↦ v.val.1) (H₀.apply_symm_apply I)))
  exact ⟨W,hPt ▸ hW,hWE⟩

end QtSelection.LR.Horn
