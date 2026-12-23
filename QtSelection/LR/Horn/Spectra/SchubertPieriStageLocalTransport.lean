import QtSelection.LR.Horn.Spectra.SchubertPieriStageImplicitChart
import QtSelection.LR.Horn.Spectra.LocalIncidenceChartTransfer
import QtSelection.LR.Horn.Spectra.SchubertChevalleyRelativeOpen

/-!
# The polynomial section in the actual intermediate branch

The intermediate polynomial equations present an open pivot chart
of the normalized moving pencil incidence. The chart preserves the
retained frame projection and the pencil parameter.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p m : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ
private abbrev Base (n : ℕ) := Frames n × ℂ

variable (S₀ : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) {S : Finset (Fin n)}
  (d : SchubertAdjacentPivot (K 1) S p)
  (a b : Fin p → Fin n) (j : Fin p) (O : Finset (Fin n)) (l : ℕ)

private abbrev Supported := ((Finset.univ.image a) ∪ O)ᶜ
private abbrev Adjacent := SchubertAdjacentFrameIncidence S₀ K (1 : Fin 3) d

/-- The actual supported-pencil branch in the smaller pivot chart. -/
abbrev SchubertPieriStageNormalizedIncidence :=
  {w : Adjacent S₀ K d × ℂ //
    (((grassmannianCoordinatePlane w.1.val.1).map (parameterFrameMatrix w.1.val.2 1).mulVecLin).map
      (pieriReverseRead n)) ⊓ coordinatePieriSection (Supported a O)
        (pieriCoordinateCut (Supported a O) (b j).val) l w.2 ≠ ⊥}

variable (hS₀ : S₀.card = p) (hK : ∀ i, (K i).card = p)
  (e : Fin m ⊕ Fin 1 ≃ Fin (j.val+1)) (c : Fin m ⊕ Unit ≃ Fin (j.val+1))

private abbrev Params := SchubertFrameVariable S₀ K → ℂ
private abbrev ParamOpen := SchubertInvertibleParameters S₀ K
private abbrev Raw := (Params S₀ K × ℂ) × Base n
private abbrev H := schubertChevalleyParameterHomeomorph S₀ K 1 d hS₀ hK
private abbrev Invertible (x : Frames n) := ∀ i, (parameterFrameMatrix x i).det ≠ 0
private abbrev FEquation :=
  schubertChevalleyFrameEquation (schubertFrameParameterPolynomial S₀ K) (1 : Fin 3)
    (d.s d.pivot) (d.t d.pivot) (Prod.fst : Base n → Frames n)
private abbrev Graph := schubertPieriStageGraphMatrix S₀ K hK d a b j O l e c
private abbrev BlockOpen (x : Raw S₀ K) : Prop := ((Graph S₀ K d a b j O l hK e c x).toBlocks₁₁).det ≠ 0
private abbrev Cut := SchubertPieriStageAnalyticIncidence S₀ K hK d a b j O l e c
private abbrev CutOpen : Set (Cut S₀ K d a b j O l hK e c) :=
  {x | Invertible x.val.2.1 ∧ BlockOpen S₀ K d a b j O l hK e c x.val}

private def rawStageBranch (w : SchubertPieriStageNormalizedIncidence S₀ K d a b j O l) : Raw S₀ K :=
  let z := (H S₀ K d hS₀ hK).symm w.val.1
  ((z.1.val,z.2),(w.val.1.val.2,w.val.2))

private abbrev BranchOpen : Set (SchubertPieriStageNormalizedIncidence S₀ K d a b j O l) :=
  {w | BlockOpen S₀ K d a b j O l hK e c (rawStageBranch S₀ K d a b j O l hS₀ hK w)}

private theorem continuous_rawStageBranch :
    Continuous (rawStageBranch S₀ K d a b j O l hS₀ hK) := by
  have hW : Continuous (fun w : SchubertPieriStageNormalizedIncidence S₀ K d a b j O l ↦ w.val) :=
    continuous_subtype_val
  let E := H S₀ K d hS₀ hK
  have hParam := E.symm.continuous.comp (continuous_fst.comp hW)
  exact ((continuous_subtype_val.comp (continuous_fst.comp hParam)).prodMk (continuous_snd.comp hParam)).prodMk
    ((continuous_snd.comp (continuous_subtype_val.comp (continuous_fst.comp hW))).prodMk (continuous_snd.comp hW))

private theorem isOpen_blockOpen : IsOpen {x : Raw S₀ K | BlockOpen S₀ K d a b j O l hK e c x} := by
  have h : Continuous (fun x ↦ ((Graph S₀ K d a b j O l hK e c x).toBlocks₁₁).det) :=
    continuous_iff_continuousAt.mpr (fun x ↦
      (analyticAt_pieriRowCutPivotDet _ x
        (analyticAt_schubertPieriStageGraphMatrix_entry S₀ K hK d a b j O l e c x)).continuousAt)
  exact isOpen_ne.preimage h

private theorem frameParameter_invertible (x : Raw S₀ K)
    (hEq : FEquation S₀ K d x = 0) (hInv : Invertible x.2.1) :
    ∀ i, (parameterFrameMatrix (schubertFrameProjection S₀ K x.1.1) i).det ≠ 0 := by
  have h : schubertTransvectFrameTuple (1 : Fin 3) (d.s d.pivot) (d.t d.pivot) x.1.2
      (schubertFrameProjection S₀ K x.1.1) = x.2.1 := sub_eq_zero.mp hEq
  intro i
  have hDet := hInv i
  rw [← h, det_parameterFrameMatrix_schubertTransvectFrameTuple _ _ _ _ d.lt_pivot.ne.symm] at hDet
  exact hDet

private theorem stage_equations_iff_meet
    (ha : StrictAnti a) (hb : StrictAnti b) (hSlots : ∀ i, d.s i = (b i).rev)
    (hPivot : d.pivot ≤ j) (hBefore : ∀ i < j, b i = a i) (hShift : a j < b j)
    (q : ParamOpen S₀ K × ℂ) (u : ℂ)
    (hBlock : BlockOpen S₀ K d a b j O l hK e c ((q.1.val,q.2),((H S₀ K d hS₀ hK q).val.2,u))) :
    let x := ((q.1.val,q.2),((H S₀ K d hS₀ hK q).val.2,u))
    (schubertPieriStageGapEquation S₀ K hK d a b j O l e c x = 0 ∧
      schubertPieriStageExtraEquation S₀ K hK d a b j O l e c x = 0) ↔
      (((grassmannianCoordinatePlane (H S₀ K d hS₀ hK q).val.1).map
        (parameterFrameMatrix (H S₀ K d hS₀ hK q).val.2 1).mulVecLin).map
        (pieriReverseRead n)) ⊓ coordinatePieriSection (Supported a O)
          (pieriCoordinateCut (Supported a O) (b j).val) l u ≠ ⊥ := by
  dsimp only
  let A := schubertPieriStageShiftedColumns S₀ K hK d (q.1.val,q.2)
  let B := (schubertFrameImageColumnPolynomial S₀ K hK 1).map (MvPolynomial.eval q.1.val)
  let N := Matrix.transvection (d.s d.pivot) (d.t d.pivot) q.2
  let w := H S₀ K d hS₀ hK q
  let W := grassmannianCoordinatePlane w.val.1
  have hEq : A = N * B := schubertPieriStageShiftedColumns_eq_transvection S₀ K hK d (q.1.val,q.2)
  have hNorm := schubertPieriStageShiftedColumns_pivot S₀ K hK d (q.1.val,q.2)
  have hNormB : B.submatrix d.t id = 1 := eval_schubertCellColumnPolynomial_pivot (K 1) (hK 1) _ _
  have hSuppB : ∀ i r, d.t i < r → B r i = 0 := eval_schubertCellColumnPolynomial_above (K 1) (hK 1) _ _
  have hSupp (i : Fin p) (r : Fin n) (hr : (b i).rev < r) : A r i = 0 := by
    rw [hEq]
    exact transvection_preserves_larger_column_support d.s d.t d.pivot d.lt_pivot d.unchanged B hNormB hSuppB
      q.2 i r ((hSlots i).symm ▸ hr)
  have hLater (i : Fin p) (hi : j < i) : d.t i = (b i).rev :=
    (d.unchanged i (ne_of_gt (hPivot.trans_lt hi))).symm.trans (hSlots i)
  have hFrame : parameterFrameMatrix w.val.2 1 = N * parameterFrameMatrix (schubertFrameProjection S₀ K q.1.val) 1 := by
    change parameterFrameMatrix (schubertTransvectFrameTuple (1 : Fin 3)
      (d.s d.pivot) (d.t d.pivot) q.2 (schubertFrameProjection S₀ K q.1.val)) 1 = _
    exact parameterFrameMatrix_schubertTransvectFrameTuple_eq _ _ _ _ _
  have hBase := range_eval_schubertFrameImageColumnPolynomial S₀ K hS₀ hK 1 q.1
  change B.mulVecLin.range = W.map (parameterFrameMatrix (schubertFrameProjection S₀ K q.1.val) 1).mulVecLin at hBase
  have hRange : A.mulVecLin.range = W.map (parameterFrameMatrix w.val.2 1).mulVecLin := by
    rw [hEq, range_mulVecLin_mul N B, hBase, hFrame, Matrix.mulVecLin_mul, Submodule.map_comp]
  have hMeet := pieriStageMeet_iff_rowResidual_and_additionalRead j c a b ha hb hBefore hShift O l u e d.t hLater
    A hNorm hSupp hBlock
  dsimp only at hMeet
  rw [← hRange]
  refine (and_congr ?_ Iff.rfl).trans hMeet.symm
  constructor
  · intro he
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact he
  · intro he
    exact congrFun he 0

variable (ha : StrictAnti a) (hb : StrictAnti b) (hSlots : ∀ i, d.s i = (b i).rev)
  (hPivot : d.pivot ≤ j) (hBefore : ∀ i < j, b i = a i) (hShift : a j < b j)

/-- The analytic section and the actual normalized branch have
homeomorphic open block charts. -/
def schubertPieriStageNormalizedIncidenceHomeomorph :
    CutOpen S₀ K d a b j O l hK e c ≃ₜ BranchOpen S₀ K d a b j O l hS₀ hK e c := by
  let E := H S₀ K d hS₀ hK
  let X := CutOpen S₀ K d a b j O l hK e c
  let Y := BranchOpen S₀ K d a b j O l hS₀ hK e c
  let q (x : X) : ParamOpen S₀ K × ℂ :=
    (⟨x.val.val.1.1, frameParameter_invertible S₀ K d x.val.val (congrArg Prod.fst x.val.property.1)
      x.property.1⟩,x.val.val.1.2)
  have hFrame (x : X) : (E (q x)).val.2 = x.val.val.2.1 := by
    rw [schubertChevalleyParameterHomeomorph_frame]
    exact sub_eq_zero.mp (congrArg Prod.fst x.val.property.1)
  let r := rawStageBranch S₀ K d a b j O l hS₀ hK
  let z (x : X) : SchubertPieriStageNormalizedIncidence S₀ K d a b j O l := by
    have hBlock : BlockOpen S₀ K d a b j O l hK e c (((q x).1.val,(q x).2),((E (q x)).val.2,x.val.val.2.2)) := by
      rw [hFrame]
      exact x.property.2
    refine ⟨(E (q x),x.val.val.2.2),(stage_equations_iff_meet S₀ K d a b j O l hS₀ hK e c
      ha hb hSlots hPivot hBefore hShift (q x) x.val.val.2.2 hBlock).mp ?_⟩
    rw [hFrame]
    exact ⟨x.val.property.2,congrArg Prod.snd x.val.property.1⟩
  have hRaw (x : X) : r (z x) = x.val.val := by
    change (((E.symm (E (q x))).1.val,(E.symm (E (q x))).2),((E (q x)).val.2,x.val.val.2.2)) = _
    simp only [E.symm_apply_apply,hFrame,q]
  let f (x : X) : Y := ⟨z x,by
    change BlockOpen S₀ K d a b j O l hK e c (r (z x))
    rw [hRaw x]
    exact x.property.2⟩
  let g (w : Y) : X := by
    let p := E.symm w.val.val.1
    have hW : E p = w.val.val.1 := E.apply_symm_apply _
    have hEq := (schubertChevalleyParameterHomeomorph_frame S₀ K 1 d hS₀ hK p).symm.trans
      (congrArg (fun z : Adjacent S₀ K d ↦ z.val.2) hW)
    have hBlock : BlockOpen S₀ K d a b j O l hK e c ((p.1.val,p.2),((E p).val.2,w.val.val.2)) := by
      rw [hW]
      exact w.property
    have hMeet := stage_equations_iff_meet S₀ K d a b j O l hS₀ hK e c ha hb hSlots hPivot hBefore hShift
      p w.val.val.2 hBlock
    dsimp only at hMeet
    rw [hW] at hMeet
    have hRow := hMeet.mpr w.val.property
    exact ⟨⟨r w.val,Prod.ext (sub_eq_zero.mpr hEq) hRow.2,hRow.1⟩,w.val.val.1.property.1,w.property⟩
  have hLeft : Function.LeftInverse g f := by
    intro x
    exact Subtype.ext (Subtype.ext (hRaw x))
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
    exact (continuous_rawStageBranch S₀ K d a b j O l hS₀ hK).comp continuous_subtype_val
  exact {
    toFun := f
    invFun := g
    left_inv := hLeft
    right_inv := hRight
    continuous_toFun := hF
    continuous_invFun := hG }

private theorem stageNormalizedIncidenceHomeomorph_base (x : CutOpen S₀ K d a b j O l hK e c) :
    let z := schubertPieriStageNormalizedIncidenceHomeomorph S₀ K d a b j O l hS₀ hK e c
      ha hb hSlots hPivot hBefore hShift x
    (z.val.val.1.val.2,z.val.val.2) = x.val.val.2 := by
  dsimp only
  apply Prod.ext
  · change (H S₀ K d hS₀ hK _).val.2 = _
    rw [schubertChevalleyParameterHomeomorph_frame]
    exact sub_eq_zero.mp (congrArg Prod.fst x.val.property.1)
  · rfl

/-- The regular retained child gives a local inverse of the actual
normalized nonterminal branch projection. -/
theorem exists_openPartialHomeomorph_schubertPieriStageNormalizedIncidence
    (ha : StrictAnti a) (hb : StrictAnti b) (hSlots : ∀ i, d.s i = (b i).rev)
    (hBefore : ∀ i < j, b i = a i) (hShift : a j < b j)
    (k : Fin (j.val+1)) (hk : pieriTerminalPrefix j k = d.pivot)
    (hc : c (.inr ()) = k) (hAlign : ∀ i, e (.inl i) = c (.inl i))
    (hSurvive : b j ∈ Supported a O) (hCut : pieriCoordinateCut (Supported a O) (b j).val < l)
    (hl : l ≤ (Supported a O).card)
    (x : ParamOpen S₀ K) (y : Frames n) (hy : Invertible y)
    (hAt : schubertPieriChildProjection S₀ K hK d.pivot O x.val = (y,0))
    (D : Params S₀ K ≃L[ℂ] (Frames n × (O → ℂ)))
    (hD : HasStrictFDerivAt (schubertPieriChildProjection S₀ K hK d.pivot O)
      (D : Params S₀ K →L[ℂ] (Frames n × (O → ℂ))) x.val) :
    ∃ V : OpenPartialHomeomorph (SchubertPieriStageNormalizedIncidence S₀ K d a b j O l) (Base n),
      (∃ w ∈ V.source, w.val = (H S₀ K d hS₀ hK (x,0),0)) ∧
      EqOn V (fun w : SchubertPieriStageNormalizedIncidence S₀ K d a b j O l ↦ (w.val.1.val.2,w.val.2)) V.source := by
  have hPivot : d.pivot ≤ j := (mem_range_pieriTerminalPrefix_iff j d.pivot).mp ⟨k,hk⟩
  obtain ⟨U,⟨z,hz,hzU⟩,hU⟩ := exists_openPartialHomeomorph_schubertPieriStageAnalyticIncidence
    S₀ K hK d a b j O l e c hb hSlots k hk hc hAlign hSurvive hCut hl x.val y hAt D hD
  have hOpen : IsOpen (CutOpen S₀ K d a b j O l hK e c) :=
    ((isOpen_invertible_parameterFrames (n := n) (ρ := Fin 3)).preimage
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).inter
        ((isOpen_blockOpen S₀ K d a b j O l hK e c).preimage continuous_subtype_val)
  have hBlock : BlockOpen S₀ K d a b j O l hK e c ((x.val,0),(y,0)) := by
    let A := schubertPieriStageShiftedColumns S₀ K hK d (x.val,0)
    have hUnchanged (i : Fin p) (hi : i ≠ pieriTerminalPrefix j k) : d.t i = (b i).rev :=
      (d.unchanged i (hk ▸ hi)).symm.trans (hSlots i)
    have hCenter := pieriStageGraphCenter a b hb j O l hSurvive hCut hl k e c hc hAlign d.t hUnchanged A
      (schubertPieriStageShiftedColumns_pivot S₀ K hK d (x.val,0))
    dsimp only at hCenter
    change (pieriStageSquareMatrix j c (Supported a O) b l 0 e A).toBlocks₁₁.det ≠ 0
    rw [hCenter.1,Matrix.det_one]
    exact one_ne_zero
  have hzOpen : z ∈ CutOpen S₀ K d a b j O l hK e c := by
    change Invertible z.val.2.1 ∧ BlockOpen S₀ K d a b j O l hK e c z.val
    rw [hz]
    exact ⟨hy,hBlock⟩
  let z₀ : CutOpen S₀ K d a b j O l hK e c := ⟨z,hzOpen⟩
  let E := schubertPieriStageNormalizedIncidenceHomeomorph S₀ K d a b j O l hS₀ hK e c
    ha hb hSlots hPivot hBefore hShift
  have hBranchOpen : IsOpen (BranchOpen S₀ K d a b j O l hS₀ hK e c) :=
    (isOpen_blockOpen S₀ K d a b j O l hK e c).preimage (continuous_rawStageBranch S₀ K d a b j O l hS₀ hK)
  obtain ⟨V,hV,hVeq⟩ := exists_openPartialHomeomorph_of_open_subtype_homeomorph hOpen hBranchOpen E
    (fun u : Cut S₀ K d a b j O l hK e c ↦ u.val.2)
    (fun w : SchubertPieriStageNormalizedIncidence S₀ K d a b j O l ↦ (w.val.1.val.2,w.val.2))
    (stageNormalizedIncidenceHomeomorph_base S₀ K d a b j O l hS₀ hK e c ha hb hSlots hPivot hBefore hShift)
    z₀ U hzU (fun u _ ↦ congrFun hU u)
  refine ⟨V,⟨(E z₀).val,hV,?_⟩,hVeq⟩
  have hx : (⟨z.val.1.1, frameParameter_invertible S₀ K d z.val (congrArg Prod.fst z.property.1)
      hzOpen.1⟩ : ParamOpen S₀ K) = x :=
    Subtype.ext (congrArg (fun z : Raw S₀ K ↦ z.1.1) hz)
  change (H S₀ K d hS₀ hK (_,z.val.1.2),z.val.2.2) = _
  rw [hx]
  exact Prod.ext (congrArg (fun t ↦ H S₀ K d hS₀ hK (x,t)) (congrArg (fun z : Raw S₀ K ↦ z.1.2) hz))
    (congrArg (fun z : Raw S₀ K ↦ z.2.2) hz)

end QtSelection.LR.Horn
