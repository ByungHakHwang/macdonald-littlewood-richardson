import QtSelection.LR.Horn.Spectra.SchubertPieriRowSection
import QtSelection.LR.Horn.Spectra.SchubertPieriRowResidualAnalytic

/-!
# The Schur residual in the moving horizontal row chart

The omitted rows of the shifted normalized columns give a polynomial
vector section for the row incidence. A nonzero upper block
determinant supplies the open domain of this equation.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p d m : ℕ}

private abbrev Frames (m n : ℕ) := Fin m × Fin n × Fin n → ℂ

variable (S₀ : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) (hK : ∀ j, (K j).card = p)
  (s : Fin p → Fin n)

private abbrev t := (K 1).orderEmbOfFin (hK 1)
private abbrev Gap := PieriPivotGap s (t K hK) → ℂ
private abbrev Params := SchubertFrameVariable S₀ K → ℂ
private abbrev Raw := (Params S₀ K × Gap K hK s) × Frames 4 n

/-- Polynomial plane columns after inserting the horizontal gaps. -/
def schubertPieriShiftedColumns (q : Params S₀ K × Gap K hK s) : Matrix (Fin n) (Fin p) ℂ :=
  (schubertFrameImageColumnPolynomial S₀ K hK 1).map (MvPolynomial.eval q.1) +
    pieriPivotGapMatrix s (t K hK) q.2

private theorem shiftColumns_eq_shear (q : Params S₀ K × Gap K hK s) :
    schubertPieriShiftedColumns S₀ K hK s q =
      (1 + pieriPivotGapShearPart s (t K hK) q.2) *
        (schubertFrameImageColumnPolynomial S₀ K hK 1).map (MvPolynomial.eval q.1) := by
  symm
  apply pieriPivotGapShear_mul_of_normalized
  exact eval_schubertCellColumnPolynomial_pivot (K 1) (hK 1) _ q.1

private theorem analyticAt_shiftedColumns_entry (q : Raw S₀ K hK s) (i : Fin n) (j : Fin p) :
    AnalyticAt ℂ (fun z : Raw S₀ K hK s ↦ schubertPieriShiftedColumns S₀ K hK s z.1 i j) q := by
  let A := Params S₀ K
  let B := Gap K hK s
  let L : Raw S₀ K hK s →L[ℂ] A :=
    (ContinuousLinearMap.fst ℂ A B).comp (ContinuousLinearMap.fst ℂ (A × B) (Frames 4 n))
  let R : Raw S₀ K hK s →L[ℂ] B :=
    (ContinuousLinearMap.snd ℂ A B).comp (ContinuousLinearMap.fst ℂ (A × B) (Frames 4 n))
  have hBase (u : SchubertFrameVariable S₀ K) : AnalyticAt ℂ (fun z : Raw S₀ K hK s ↦ z.1.1 u) q :=
    ((ContinuousLinearMap.proj u).comp L).analyticAt q
  have hGap : AnalyticAt ℂ (fun z : Raw S₀ K hK s ↦ pieriPivotGapMatrix s (t K hK) z.1.2 i j) q := by
    by_cases hij : t K hK j < i ∧ i ≤ s j
    · simp only [pieriPivotGapMatrix, Matrix.of_apply, dite_eq_left hij]
      exact ((ContinuousLinearMap.proj ⟨(j,i),hij⟩).comp R).analyticAt q
    · simpa only [pieriPivotGapMatrix, Matrix.of_apply, dite_eq_right hij] using analyticAt_const
  exact (AnalyticAt.aeval_mvPolynomial hBase (schubertFrameImageColumnPolynomial S₀ K hK 1 i j)).add hGap

variable (e : Fin m ⊕ Fin d ≃ PieriOmittedRow n (n-p+1-d)) (c : Fin m ⊕ Unit ≃ Fin p)

/-- Omitted row matrix in the moving horizontal pivot parameters. -/
def schubertPieriSectionMatrix (q : Raw S₀ K hK s) : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Unit) ℂ :=
  pieriRowCutMatrix e c (parameterFrameMatrix q.2 1) (parameterFrameMatrix q.2 2)
    (schubertPieriShiftedColumns S₀ K hK s q.1)

/-- Polynomial vector row section in a chart with a chosen upper block. -/
def schubertPieriSectionResidual (q : Raw S₀ K hK s) : Fin d → ℂ :=
  pieriRowCutResidual (schubertPieriSectionMatrix S₀ K hK s e c q)

/-- Open region where the chosen upper rows and columns are independent. -/
def schubertPieriSectionOpen : Set (Raw S₀ K hK s) :=
  {q | (schubertPieriSectionMatrix S₀ K hK s e c q).toBlocks₁₁.det ≠ 0}

private theorem analyticAt_sectionMatrix_entry (q : Raw S₀ K hK s) (i : Fin m ⊕ Fin d) (j : Fin m ⊕ Unit) :
    AnalyticAt ℂ (fun z ↦ schubertPieriSectionMatrix S₀ K hK s e c z i j) q := by
  apply analyticAt_pieriRowCutMatrix_entry
  · intro u v
    exact ((ContinuousLinearMap.proj (1,u,v)).comp (ContinuousLinearMap.snd ℂ _ _)).analyticAt q
  · intro u v
    exact ((ContinuousLinearMap.proj (2,u,v)).comp (ContinuousLinearMap.snd ℂ _ _)).analyticAt q
  · exact analyticAt_shiftedColumns_entry S₀ K hK s q

theorem analyticAt_schubertPieriSectionResidual (q : Raw S₀ K hK s) :
    AnalyticAt ℂ (schubertPieriSectionResidual S₀ K hK s e c) q :=
  analyticAt_pieriRowCutResidual _ q (analyticAt_sectionMatrix_entry S₀ K hK s e c q)

theorem isOpen_schubertPieriSectionOpen : IsOpen (schubertPieriSectionOpen S₀ K hK s e c) := by
  have h : Continuous (fun q ↦ (schubertPieriSectionMatrix S₀ K hK s e c q).toBlocks₁₁.det) :=
    continuous_iff_continuousAt.mpr (fun q ↦
      (analyticAt_pieriRowCutPivotDet _ q (analyticAt_sectionMatrix_entry S₀ K hK s e c q)).continuousAt)
  exact isOpen_ne.preimage h

variable (hs : StrictMono s) (hLe : ∀ i, t K hK i ≤ s i) (hSep : ∀ i j, i < j → s i < t K hK j)
  (hS₀ : S₀.card = p)

private abbrev gapChart := schubertPieriMultiFrameParameterHomeomorph S₀ K 1 (hK 1) s hs hLe hSep hS₀
  (fun j ↦ (hK j).trans hS₀.symm)

/-- On compatible invertible frame tuples, the polynomial Schur
residual cuts out the actual row intersection. -/
theorem schubertPieriSectionResidual_eq_zero_iff (a : SchubertInvertibleParameters S₀ K × Gap K hK s)
    (y : Frames 4 n) (hInv : (parameterFrameMatrix y 1).det ≠ 0)
    (hFrames : schubertPieriGapFrameProjection (schubertFrameParameterPolynomial S₀ K) 1 s (t K hK) (a.1.val,a.2) =
      chevalleyDropRowFrame y)
    (hBlock : ((a.1.val,a.2),y) ∈ schubertPieriSectionOpen S₀ K hK s e c) :
    schubertPieriSectionResidual S₀ K hK s e c ((a.1.val,a.2),y) = 0 ↔
      grassmannianCoordinatePlane (gapChart S₀ K hK s hs hLe hSep hS₀ a).val.1 ⊓
        (coordinateHead n (n-p+1-d)).comap (parameterFrameMatrix y 2).mulVecLin ≠ ⊥ := by
  let B := (schubertFrameImageColumnPolynomial S₀ K hK 1).map (MvPolynomial.eval a.1.val)
  let A := schubertPieriShiftedColumns S₀ K hK s (a.1.val,a.2)
  let N := 1 + pieriPivotGapShearPart s (t K hK) a.2
  have hA : A = N * B := shiftColumns_eq_shear S₀ K hK s (a.1.val,a.2)
  have hB : B.submatrix (t K hK) id = 1 :=
    eval_schubertCellColumnPolynomial_pivot (K 1) (hK 1) _ a.1.val
  have hInjB : Function.Injective B.mulVecLin := by
    intro v w h
    funext j
    have hRead := normalized_matrix_mulVec_read (t K hK) B hB
    exact (hRead v j).symm.trans ((congrFun h _).trans (hRead w j))
  have hInjA : Function.Injective A.mulVecLin := by
    rw [hA, Matrix.mulVecLin_mul]
    exact (Matrix.mulVec_injective_of_det_ne_zero
      (det_one_add_pieriPivotGapShearPart_ne_zero s _ (t K hK).strictMono hSep a.2)).comp hInjB
  let H := gapChart S₀ K hK s hs hLe hSep hS₀
  let w := H a
  let W := grassmannianCoordinatePlane w.val.1
  have hFrame : parameterFrameMatrix y 1 = N * parameterFrameMatrix (schubertFrameProjection S₀ K a.1.val) 1 := by
    have h := congrArg (fun q : Frames 3 n ↦ parameterFrameMatrix q 1) hFrames
    rw [← schubertPieriMultiFrameParameterHomeomorph_frame S₀ K 1 (hK 1) s hs hLe hSep hS₀
      (fun j ↦ (hK j).trans hS₀.symm) a] at h
    change parameterFrameMatrix (schubertMultiplyFrameTuple (1 : Fin 3) N (schubertFrameProjection S₀ K a.1.val)) 1 = _ at h
    rw [parameterFrameMatrix_schubertMultiplyFrameTuple_eq, parameterFrameMatrix_chevalleyDropRowFrame_one] at h
    exact h.symm
  have hBase := range_eval_schubertFrameImageColumnPolynomial S₀ K hS₀ hK 1 a.1
  change B.mulVecLin.range = W.map (parameterFrameMatrix (schubertFrameProjection S₀ K a.1.val) 1).mulVecLin at hBase
  have hRange : A.mulVecLin.range = W.map (parameterFrameMatrix y 1).mulVecLin := by
    rw [hA, range_mulVecLin_mul, hBase, hFrame, Matrix.mulVecLin_mul, Submodule.map_comp]
  exact (exists_ne_zero_mulVec_eq_zero_iff_pieriRowCutResidual _ hBlock).symm.trans
    (exists_ne_zero_pieriRowCutMatrix_mulVec_eq_zero_iff e c _ _ hInv A hInjA W hRange)

/-- The explicit Schur residual gives a local inverse of the genuine
four-frame projection at every transverse solution in its open chart. -/
theorem exists_openPartialHomeomorph_schubertPieriSectionResidual
    (L : Fin 4 → Finset (Fin n)) (hp : p ≤ n) (hp₀ : 0 < p) (R : SchubertLabel n p)
    (hR : R.val = rowShape d) (hRef : S₀ = terminalSchubertReference n p)
    (h0 : L 0 = K 0) (h1 : L 1 = Finset.univ.image s)
    (h2 : L 2 = schubertLabelSlots hp (schubertLabelDual hp R)) (h3 : L 3 = K 2)
    (a : SchubertInvertibleParameters S₀ K) (y₀ : Frames 4 n)
    (hy : ∀ j, (parameterFrameMatrix y₀ j).det ≠ 0)
    (ha : chevalleyDropRowFrame y₀ = schubertFrameProjection S₀ K a.val)
    (hBlock : ((a.val,0),y₀) ∈ schubertPieriSectionOpen S₀ K hK s e c)
    (D : Params S₀ K ≃L[ℂ] Frames 3 n)
    (hD : HasStrictFDerivAt (schubertFrameProjection S₀ K) (D : Params S₀ K →L[ℂ] Frames 3 n) a.val)
    (hOrdinary : ∀ᶠ x in 𝓝 a.val, schubertPieriSectionResidual S₀ K hK s e c ((x,0),y₀) = 0)
    (C : Gap K hK s ≃L[ℂ] (Fin d → ℂ))
    (hGap : HasStrictFDerivAt (fun u ↦ schubertPieriSectionResidual S₀ K hK s e c ((a.val,u),y₀))
      (C : Gap K hK s →L[ℂ] (Fin d → ℂ)) 0) :
    ∃ V : OpenPartialHomeomorph (headFlagIncidenceSet L p) (Frames 4 n),
      (∃ w ∈ V.source, w.val = ((gapChart S₀ K hK s hs hLe hSep hS₀ (a,0)).val.1,y₀)) ∧
      EqOn V (fun z : headFlagIncidenceSet L p ↦ z.val.2) V.source := by
  let H := schubertPieriSectionResidual S₀ K hK s e c
  let O := schubertPieriSectionOpen S₀ K hK s e c
  have hAt : H ((a.val,0),y₀) = 0 := hOrdinary.self_of_nhds
  have hLeft : HasStrictFDerivAt (fun x ↦ H ((x,0),y₀)) (0 : Params S₀ K →L[ℂ] (Fin d → ℂ)) a.val :=
    (hasStrictFDerivAt_const (0 : Fin d → ℂ) a.val).congr_of_eventuallyEq (hOrdinary.mono fun _ h ↦ h.symm)
  apply exists_openPartialHomeomorph_schubertPieriRowSection S₀ K (hK 1) s hs hLe hSep hS₀
    (fun j ↦ (hK j).trans hS₀.symm) L H O hp hp₀ R hR hRef h0 h1 h2 h3 ?_
    a y₀ hy ha (isOpen_schubertPieriSectionOpen S₀ K hK s e c) hBlock D hD
    (analyticAt_schubertPieriSectionResidual S₀ K hK s e c _) hAt C hLeft hGap
  intro q hF hI hO
  apply schubertPieriSectionResidual_eq_zero_iff S₀ K hK s e c hs hLe hSep hS₀ q.1 q.2 (hI 1) _ hO
  exact sub_eq_zero.mp hF

end QtSelection.LR.Horn
