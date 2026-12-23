import QtSelection.LR.Horn.Spectra.SchubertPieriFourFrameChart

/-!
# Local regularity of a horizontal row section

An invertible ordinary Schubert derivative and an independent vector of
row derivatives give a local inverse of the actual four-frame incidence.
The row equations need only represent the intersection on an open
neighborhood of the central point.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p d : ℕ}

private abbrev Frames (m n : ℕ) := Fin m × Fin n × Fin n → ℂ
private abbrev Invertible (y : Frames 4 n) := ∀ j, (parameterFrameMatrix y j).det ≠ 0

variable (S₀ : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) (hT : (K 1).card = p) (s : Fin p → Fin n)

private abbrev t := (K 1).orderEmbOfFin hT
private abbrev Gap := PieriPivotGap s (t K hT) → ℂ
private abbrev Params := SchubertFrameVariable S₀ K → ℂ
private abbrev Raw := (Params S₀ K × Gap K hT s) × Frames 4 n
private abbrev ValidRaw := (SchubertInvertibleParameters S₀ K × Gap K hT s) × Frames 4 n

variable (hs : StrictMono s) (hLe : ∀ i, t K hT i ≤ s i) (hSep : ∀ i j, i < j → s i < t K hT j)
  (hS₀ : S₀.card = p) (hK : ∀ j, (K j).card = S₀.card)

private abbrev gapChart := schubertPieriMultiFrameParameterHomeomorph S₀ K 1 hT s hs hLe hSep hS₀ hK

private abbrev frameEquation (q : Raw S₀ K hT s) : Frames 3 n :=
  schubertPieriGapFrameProjection (schubertFrameParameterPolynomial S₀ K) 1 s (t K hT) q.1 -
    chevalleyDropRowFrame q.2

private def rawValue (q : ValidRaw S₀ K hT s) : Raw S₀ K hT s := ((q.1.1.val,q.1.2),q.2)

private theorem continuous_rawValue : Continuous (rawValue S₀ K hT s) :=
  ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
    (continuous_snd.comp continuous_fst)).prodMk continuous_snd

private theorem frameEquation_zero_iff_of_valid (q : ValidRaw S₀ K hT s) :
    frameEquation S₀ K hT s (rawValue S₀ K hT s q) = 0 ↔
      (gapChart S₀ K hT s hs hLe hSep hS₀ hK q.1).val.2 = chevalleyDropRowFrame q.2 := by
  rw [frameEquation, sub_eq_zero, schubertPieriMultiFrameParameterHomeomorph_frame]
  rfl

private theorem invertible_of_frameEquation (q : Raw S₀ K hT s)
    (hq : frameEquation S₀ K hT s q = 0) (hy : Invertible q.2) :
    ∀ j, (parameterFrameMatrix (schubertFrameProjection S₀ K q.1.1) j).det ≠ 0 := by
  let N := pieriPivotGapShearPart s (t K hT) q.1.2
  have he : schubertMultiplyFrameTuple (1 : Fin 3) (1 + N) (schubertFrameProjection S₀ K q.1.1) =
      chevalleyDropRowFrame q.2 := by
    rw [frameEquation, sub_eq_zero] at hq
    rw [← hq]
    funext i
    by_cases hi : i.1 = 1
    · simp only [schubertMultiplyFrameTuple, schubertPieriGapFrameProjection, ite_eq_left hi]
      rfl
    · simp only [schubertMultiplyFrameTuple, schubertPieriGapFrameProjection, ite_eq_right hi]
      rfl
  intro j
  have he' := congrArg (fun x : Frames 3 n ↦ parameterFrameMatrix x j) he
  have hd : (parameterFrameMatrix (chevalleyDropRowFrame q.2) j).det ≠ 0 := by
    fin_cases j
    · exact hy 0
    · exact hy 1
    · exact hy 3
  by_cases hj : j = 1
  · subst j
    rw [parameterFrameMatrix_schubertMultiplyFrameTuple_eq] at he'
    rw [← he', Matrix.det_mul] at hd
    exact right_ne_zero_of_mul hd
  · rw [parameterFrameMatrix_schubertMultiplyFrameTuple_ne _ _ hj] at he'
    rw [he']
    exact hd

/-- The polynomial pivot chart includes the compatible four-frame row
condition on which a transverse section can be imposed. -/
abbrev SchubertPieriRowParameterIncidence :=
  {q : ValidRaw S₀ K hT s //
    frameEquation S₀ K hT s (rawValue S₀ K hT s q) = 0 ∧
    grassmannianCoordinatePlane (gapChart S₀ K hT s hs hLe hSep hS₀ hK q.1).val.1 ⊓
      (coordinateHead n (n-p+1-d)).comap (parameterFrameMatrix q.2 2).mulVecLin ≠ ⊥ ∧
    Invertible q.2}

variable (L : Fin 4 → Finset (Fin n)) (hp : p ≤ n) (hp₀ : 0 < p) (R : SchubertLabel n p)
  (hR : R.val = rowShape d) (hRef : S₀ = terminalSchubertReference n p)
  (h0 : L 0 = K 0) (h1 : L 1 = Finset.univ.image s)
  (h2 : L 2 = schubertLabelSlots hp (schubertLabelDual hp R)) (h3 : L 3 = K 2)

private abbrev ParamInc := SchubertPieriRowParameterIncidence (d := d) S₀ K hT s hs hLe hSep hS₀ hK

private def rowParameterIncidenceHomeomorph :
    ParamInc S₀ K hT s hs hLe hSep hS₀ hK (d := d) ≃ₜ chevalleyRelativeOpen L (K 1) p := by
  let H := gapChart S₀ K hT s hs hLe hSep hS₀ hK
  let E := H.prodCongr (Homeomorph.refl (Frames 4 n))
  have e : ParamInc S₀ K hT s hs hLe hSep hS₀ hK (d := d) ≃ₜ SchubertPieriFourFrameIncidence S₀ K s d :=
    E.subtype (fun u ↦ and_congr
      (frameEquation_zero_iff_of_valid S₀ K hT s hs hLe hSep hS₀ hK u) Iff.rfl)
  exact e.trans (schubertPieriFourFrameIncidenceHomeomorph S₀ K s L hp hp₀ R hR hRef h0 h1 h2 h3)

private theorem rowParameterIncidenceHomeomorph_val
    (q : ParamInc S₀ K hT s hs hLe hSep hS₀ hK (d := d)) :
    (rowParameterIncidenceHomeomorph S₀ K hT s hs hLe hSep hS₀ hK L hp hp₀ R hR hRef h0 h1 h2 h3 q).val.val =
      ((gapChart S₀ K hT s hs hLe hSep hS₀ hK q.val.1).val.1,q.val.2) := rfl

section Analytic
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
variable (H : Raw S₀ K hT s → B) (O : Set (Raw S₀ K hT s))

private abbrev Cut := vectorTransverseSectionSet (frameEquation S₀ K hT s) H 0
private abbrev cutOpen : Set (Cut S₀ K hT s H) := {q | Invertible q.val.2 ∧ q.val ∈ O}

private abbrev RowEquations :=
  ∀ q : ValidRaw S₀ K hT s,
  frameEquation S₀ K hT s (rawValue S₀ K hT s q) = 0 → Invertible q.2 → rawValue S₀ K hT s q ∈ O →
    (H (rawValue S₀ K hT s q) = 0 ↔
      grassmannianCoordinatePlane (gapChart S₀ K hT s hs hLe hSep hS₀ hK q.1).val.1 ⊓
        (coordinateHead n (n-p+1-d)).comap (parameterFrameMatrix q.2 2).mulVecLin ≠ ⊥)

private def rowCutHomeomorph (hRow : RowEquations (d := d) S₀ K hT s hs hLe hSep hS₀ hK H O) :
    cutOpen S₀ K hT s H O ≃ₜ
      {q : ParamInc S₀ K hT s hs hLe hSep hS₀ hK (d := d) // rawValue S₀ K hT s q.val ∈ O} := by
  let f (q : cutOpen S₀ K hT s H O) :
      {q : ParamInc S₀ K hT s hs hLe hSep hS₀ hK (d := d) // rawValue S₀ K hT s q.val ∈ O} := by
    let a : SchubertInvertibleParameters S₀ K :=
      ⟨q.val.val.1.1, invertible_of_frameEquation S₀ K hT s q.val.val q.val.property.1 q.property.1⟩
    let w : ValidRaw S₀ K hT s := ((a,q.val.val.1.2),q.val.val.2)
    exact ⟨⟨w, q.val.property.1,
      (hRow w q.val.property.1 q.property.1 q.property.2).mp q.val.property.2, q.property.1⟩, q.property.2⟩
  let g (q : {q : ParamInc S₀ K hT s hs hLe hSep hS₀ hK (d := d) // rawValue S₀ K hT s q.val ∈ O}) :
      cutOpen S₀ K hT s H O :=
    ⟨⟨rawValue S₀ K hT s q.val.val, q.val.property.1,
      (hRow q.val.val q.val.property.1 q.val.property.2.2 q.property).mpr q.val.property.2.1⟩,
      q.val.property.2.2, q.property⟩
  refine {
    toFun := f
    invFun := g
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have h : Continuous (fun q : cutOpen S₀ K hT s H O ↦ q.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((((continuous_fst.comp continuous_fst).comp h).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_fst).comp h)).prodMk (continuous_snd.comp h)
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_rawValue S₀ K hT s).comp (continuous_subtype_val.comp continuous_subtype_val)

omit [NormedSpace ℂ B] [CompleteSpace B] in
private theorem isOpen_cutOpen (hO : IsOpen O) : IsOpen (cutOpen S₀ K hT s H O) :=
  ((isOpen_invertible_parameterFrames (n := n) (ρ := Fin 4)).preimage
    (continuous_snd.comp continuous_subtype_val)).inter (hO.preimage continuous_subtype_val)

private theorem exists_openPartialHomeomorph_forgetOpen {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : Set X} (hT : IsOpen T) (f : X → Y) (z : T)
    (U : OpenPartialHomeomorph T Y) (hz : z ∈ U.source)
    (hU : EqOn U (fun x : T ↦ f x.val) U.source) :
    ∃ V : OpenPartialHomeomorph X Y, z.val ∈ V.source ∧ EqOn V f V.source := by
  let _ : Nonempty T := ⟨z⟩
  let I := hT.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (fun z : T ↦ z.val)
  let V := I.symm.trans U
  have hzI : z ∈ I.source := by simp [I]
  have hIZ : z.val ∈ I.target := I.map_source hzI
  have hIZ' : I.symm z.val = z := I.left_inv hzI
  refine ⟨V, ?_, ?_⟩
  · simpa [V, OpenPartialHomeomorph.trans_source, hIZ, hIZ'] using hz
  · intro z' hz'
    have hm : z' ∈ I.target ∧ I.symm z' ∈ U.source := by
      simpa [V, OpenPartialHomeomorph.trans_source] using hz'
    change U (I.symm z') = f z'
    exact (hU hm.2).trans (congrArg f (I.right_inv hm.1))

/-- Transverse vector row equations give an actual local inverse of the
four-frame projection whenever they cut out the row intersection in an
open region of the moving pivot chart. -/
theorem exists_openPartialHomeomorph_schubertPieriRowSection
    (hp : p ≤ n) (hp₀ : 0 < p) (R : SchubertLabel n p) (hR : R.val = rowShape d)
    (hRef : S₀ = terminalSchubertReference n p)
    (h0 : L 0 = K 0) (h1 : L 1 = Finset.univ.image s)
    (h2 : L 2 = schubertLabelSlots hp (schubertLabelDual hp R)) (h3 : L 3 = K 2)
    (hRow : RowEquations (d := d) S₀ K hT s hs hLe hSep hS₀ hK H O)
    (a : SchubertInvertibleParameters S₀ K) (y₀ : Frames 4 n) (hy : Invertible y₀)
    (ha : chevalleyDropRowFrame y₀ = schubertFrameProjection S₀ K a.val)
    (hO : IsOpen O) (hO₀ : ((a.val,0),y₀) ∈ O)
    (D : Params S₀ K ≃L[ℂ] Frames 3 n)
    (hD : HasStrictFDerivAt (schubertFrameProjection S₀ K) (D : Params S₀ K →L[ℂ] Frames 3 n) a.val)
    (hH : AnalyticAt ℂ H ((a.val,0),y₀)) (hAt : H ((a.val,0),y₀) = 0)
    (C : Gap K hT s ≃L[ℂ] B)
    (hLeft : HasStrictFDerivAt (fun z ↦ H ((z,0),y₀)) (0 : Params S₀ K →L[ℂ] B) a.val)
    (hRight : HasStrictFDerivAt (fun u ↦ H ((a.val,u),y₀)) (C : Gap K hT s →L[ℂ] B) 0) :
    ∃ V : OpenPartialHomeomorph (headFlagIncidenceSet L p) (Frames 4 n),
      (∃ w ∈ V.source, w.val =
        ((gapChart S₀ K hT s hs hLe hSep hS₀ hK (a,0)).val.1,y₀)) ∧
      EqOn V (fun z : headFlagIncidenceSet L p ↦ z.val.2) V.source := by
  obtain ⟨U, ⟨u, hu, huU⟩, hU⟩ := exists_openPartialHomeomorph_schubertPieriGapSection
    (schubertFrameParameterPolynomial S₀ K) 1 s (t K hT) chevalleyDropRowFrame y₀
    (analyticAt_chevalleyDropRowFrame y₀) a.val ha D hD H hH hAt C hLeft hRight
  have huO : u ∈ cutOpen S₀ K hT s H O := by
    change Invertible u.val.2 ∧ u.val ∈ O
    rw [hu]
    exact ⟨hy,hO₀⟩
  let z : cutOpen S₀ K hT s H O := ⟨u,huO⟩
  let E := rowParameterIncidenceHomeomorph S₀ K hT s hs hLe hSep hS₀ hK L hp hp₀ R hR hRef h0 h1 h2 h3
  let ROpen : Set (chevalleyRelativeOpen L (K 1) p) :=
    {w | rawValue S₀ K hT s (E.symm w).val ∈ O}
  have hROpen : IsOpen ROpen := hO.preimage ((continuous_rawValue S₀ K hT s).comp
    (continuous_subtype_val.comp E.symm.continuous))
  let J := rowCutHomeomorph S₀ K hT s hs hLe hSep hS₀ hK H O hRow
  let F : cutOpen S₀ K hT s H O ≃ₜ ROpen :=
    J.trans (E.subtype (fun q ↦ by
      change rawValue S₀ K hT s q.val ∈ O ↔ rawValue S₀ K hT s (E.symm (E q)).val ∈ O
      rw [E.symm_apply_apply]))
  have hF (q : cutOpen S₀ K hT s H O) : (F q).val.val.val.2 = q.val.val.2 := rfl
  have hw : (F z).val.val.val = ((gapChart S₀ K hT s hs hLe hSep hS₀ hK (a,0)).val.1,y₀) := by
    have ha' : (J z).val.val.1.1 = a :=
      Subtype.ext (congrArg (fun q : Raw S₀ K hT s ↦ q.1.1) hu)
    have hz' : (J z).val.val.1.2 = 0 :=
      congrArg (fun q : Raw S₀ K hT s ↦ q.1.2) hu
    change (E (J z).val).val.val = _
    rw [rowParameterIncidenceHomeomorph_val, show (J z).val.val.1 = (a,0) from Prod.ext ha' hz']
    exact Prod.ext rfl (congrArg (fun q : Raw S₀ K hT s ↦ q.2) hu)
  obtain ⟨W, hzW, hW⟩ := exists_openPartialHomeomorph_of_open_subtype_homeomorph
    (isOpen_cutOpen S₀ K hT s H O hO) hROpen F
    (fun q : Cut S₀ K hT s H ↦ q.val.2)
    (fun w : chevalleyRelativeOpen L (K 1) p ↦ w.val.val.2) hF z U huU (fun q _ ↦ congrFun hU q)
  obtain ⟨V, hzV, hV⟩ := exists_openPartialHomeomorph_forgetOpen
    (isOpen_chevalleyRelativeOpen L (K 1) hp) (fun w : headFlagIncidenceSet L p ↦ w.val.2) (F z).val W hzW hW
  exact ⟨V, ⟨(F z).val.val,hzV,hw⟩, hV⟩

end Analytic
end QtSelection.LR.Horn
