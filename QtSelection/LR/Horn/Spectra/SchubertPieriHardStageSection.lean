import QtSelection.LR.Horn.Spectra.SchubertPieriStageGapCenter
import QtSelection.LR.Horn.Spectra.SchubertPieriRowPolynomialSection

/-!
# The polynomial section for a hard Pieri successor

The hard successor moves one pivot across the entire interval of omitted
rows. At zero the scalar Schur residual and the remaining row reads are
exactly the independent gaps of that pivot.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p m : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ
private abbrev Base (n : ℕ) := Frames n × ℂ

variable (S₀ : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) (hK : ∀ i, (K i).card = p)
  (a b : Fin p → Fin n) (j : Fin p) (O : Finset (Fin n)) (l : ℕ)
  (e : Fin m ⊕ Fin 1 ≃ Fin (j.val+1)) (c : Fin m ⊕ Unit ≃ Fin (j.val+1))

private abbrev s := fun i ↦ (b i).rev
private abbrev t := (K 1).orderEmbOfFin (hK 1)
private abbrev Params := SchubertFrameVariable S₀ K → ℂ
private abbrev Gaps := PieriPivotGap (s b) (t K hK) → ℂ
private abbrev Raw := (Params S₀ K × Gaps K hK b) × Base n
private abbrev Supported := ((Finset.univ.image a) ∪ O)ᶜ
private abbrev Shifted := schubertPieriShiftedColumns S₀ K hK (s b)

/-- The square kernel matrix on the hard pivot-gap chart. -/
def schubertPieriHardStageMatrix (z : Raw S₀ K hK b) : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Unit) ℂ :=
  pieriStageSquareMatrix j c (Supported a O) b l z.2.2 e (Shifted S₀ K hK b z.1)

/-- Residual and omitted reads on the common kernel graph line. -/
def schubertPieriHardStageResidual (z : Raw S₀ K hK b) : ℂ × (O → ℂ) :=
  let M := schubertPieriHardStageMatrix S₀ K hK a b j O l e c z
  (pieriRowCutResidual M 0,pieriStageAdditionalRead j c O (Shifted S₀ K hK b z.1)
    (pieriRowCutPolynomialKernelVector M))

/-- The raw section of the full parent pencil in hard-gap coordinates. -/
abbrev SchubertPieriHardStageAnalyticIncidence :=
  vectorTransverseSectionSet (fun z : Raw S₀ K hK b ↦
    schubertPieriGapFrameProjection (schubertFrameParameterPolynomial S₀ K) 1 (s b) (t K hK) z.1 - z.2.1)
    (schubertPieriHardStageResidual S₀ K hK a b j O l e c) 0

private theorem analyticAt_hardStageShifted_entry (q : Raw S₀ K hK b) (r : Fin n) (i : Fin p) :
    AnalyticAt ℂ (fun z : Raw S₀ K hK b ↦ Shifted S₀ K hK b z.1 r i) q := by
  let F : Raw S₀ K hK b →L[ℂ] (Params S₀ K × Gaps K hK b) := ContinuousLinearMap.fst ℂ _ _
  let L : Raw S₀ K hK b →L[ℂ] Params S₀ K := (ContinuousLinearMap.fst ℂ _ _).comp F
  let R : Raw S₀ K hK b →L[ℂ] Gaps K hK b := (ContinuousLinearMap.snd ℂ _ _).comp F
  have hx (u : SchubertFrameVariable S₀ K) : AnalyticAt ℂ (fun z : Raw S₀ K hK b ↦ z.1.1 u) q :=
    ((ContinuousLinearMap.proj u).comp L).analyticAt q
  have hG : AnalyticAt ℂ (fun z : Raw S₀ K hK b ↦ pieriPivotGapMatrix (s b) (t K hK) z.1.2 r i) q := by
    by_cases h : t K hK i < r ∧ r ≤ s b i
    · simp only [pieriPivotGapMatrix,Matrix.of_apply,dite_eq_left h]
      exact ((ContinuousLinearMap.proj ⟨(i,r),h⟩).comp R).analyticAt q
    · simpa only [pieriPivotGapMatrix,Matrix.of_apply,dite_eq_right h] using analyticAt_const
  exact (AnalyticAt.aeval_mvPolynomial hx (schubertFrameImageColumnPolynomial S₀ K hK 1 r i)).add hG

theorem analyticAt_schubertPieriHardStageMatrix_entry (x : Raw S₀ K hK b)
    (i : Fin m ⊕ Fin 1) (q : Fin m ⊕ Unit) :
    AnalyticAt ℂ (fun z ↦ schubertPieriHardStageMatrix S₀ K hK a b j O l e c z i q) x := by
  let L : Raw S₀ K hK b →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ (Frames n) ℂ).comp (ContinuousLinearMap.snd ℂ _ _)
  let r := (b (pieriTerminalPrefix j (e i))).rev
  let k := pieriTerminalPrefix j (c q)
  simp only [schubertPieriHardStageMatrix,pieriStageSquareMatrix,Matrix.submatrix_apply,id_eq,Matrix.mul_apply]
  apply Finset.analyticAt_fun_sum
  intro u _
  have hR := (analyticAt_pieriTerminalHeadGauge (Supported a O) (b j) l x.2.2 r u).compContinuousLinearMap
    (u := L) (x := x)
  exact hR.mul (analyticAt_hardStageShifted_entry S₀ K hK b x u k)

theorem analyticAt_schubertPieriHardStageResidual (x : Raw S₀ K hK b) :
    AnalyticAt ℂ (schubertPieriHardStageResidual S₀ K hK a b j O l e c) x := by
  let M := schubertPieriHardStageMatrix S₀ K hK a b j O l e c
  have hM (i : Fin m ⊕ Fin 1) (q : Fin m ⊕ Unit) : AnalyticAt ℂ (fun z ↦ M z i q) x :=
    analyticAt_schubertPieriHardStageMatrix_entry S₀ K hK a b j O l e c x i q
  have hGap : AnalyticAt ℂ (fun z ↦ pieriRowCutResidual (M z) 0) x :=
    (analyticAt_pi_iff.mp (analyticAt_pieriRowCutResidual M x hM)) 0
  have hV (i : Fin m ⊕ Unit) : AnalyticAt ℂ (fun z ↦ pieriRowCutPolynomialKernelVector (M z) i) x :=
    (analyticAt_pi_iff.mp (analyticAt_pieriRowCutPolynomialKernelVector M x hM)) i
  let extra (z : Raw S₀ K hK b) : O → ℂ := pieriStageAdditionalRead j c O (Shifted S₀ K hK b z.1)
    (pieriRowCutPolynomialKernelVector (M z))
  have hE : AnalyticAt ℂ extra x := by
    apply analyticAt_pi_iff.mpr
    intro r
    change AnalyticAt ℂ (fun z : Raw S₀ K hK b ↦
      (pieriStageColumns j c (Shifted S₀ K hK b z.1) *ᵥ pieriRowCutPolynomialKernelVector (M z)) r.val.rev) x
    simp only [Matrix.mulVec,dotProduct]
    exact Finset.analyticAt_fun_sum _ (fun i _ ↦
      (analyticAt_hardStageShifted_entry S₀ K hK b x r.val.rev (pieriTerminalPrefix j (c i))).mul (hV i))
  exact hGap.prod hE

/-- The shifted image columns retain the smaller pivots, and satisfy
support in the larger Schubert incidence. -/
theorem schubertPieriHardStageColumns_normalized
    (hs : StrictMono (s b)) (hLe : ∀ i, t K hK i ≤ s b i)
    (hSep : ∀ i k, i < k → s b i < t K hK k)
    (z : Params S₀ K × Gaps K hK b) :
    (Shifted S₀ K hK b z).submatrix (t K hK) id = 1 ∧
      ∀ i r, s b i < r → Shifted S₀ K hK b z r i = 0 := by
  let v (u : SchubertFreeEntry (K 1)) : SchubertFrameVariable S₀ K := Sum.inr ⟨1,Sum.inl u⟩
  let B := (normalizedPieriPivotEquiv (K 1) (hK 1) (s b) hs hLe hSep (z.1 ∘ v,z.2))
  have hB : B.val = Shifted S₀ K hK b z := by
    change (schubertCellMatrix (K 1) (z.1 ∘ v)).submatrix id ((K 1).orderIsoOfFin (hK 1)) +
      pieriPivotGapMatrix (s b) (t K hK) z.2 = _
    simp only [Shifted,schubertPieriShiftedColumns,schubertFrameImageColumnPolynomial,eval_schubertCellColumnPolynomial]
    rfl
  have hPivot : (Shifted S₀ K hK b z).submatrix (t K hK) id = 1 := hB ▸ B.property.1
  refine ⟨hPivot,?_⟩
  exact (coordinateHeadSchubertIncidence_iff_normalized_column_support (s b) (t K hK) hs hSep _ hPivot).mp
    (hB ▸ B.property.2)

private theorem shiftedColumn_pieriPivotGap (z : Params S₀ K × Gaps K hK b)
    (u : PieriPivotGap (s b) (t K hK)) : Shifted S₀ K hK b z u.val.2 u.val.1 = z.2 u := by
  have hZero := eval_schubertCellColumnPolynomial_above (K 1) (hK 1)
    (fun w ↦ (Sum.inr ⟨(1 : Fin 3),Sum.inl w⟩ : SchubertFrameVariable S₀ K)) z.1 _ _ u.property.1
  change MvPolynomial.eval z.1 (schubertFrameImageColumnPolynomial S₀ K hK 1 u.val.2 u.val.1) +
    (if h : t K hK u.val.1 < u.val.2 ∧ u.val.2 ≤ s b u.val.1 then z.2 ⟨u.val,h⟩ else 0) = z.2 u
  rw [show MvPolynomial.eval z.1 (schubertFrameImageColumnPolynomial S₀ K hK 1 u.val.2 u.val.1) = 0 from hZero,
    dite_eq_left u.property,zero_add]

/-- At the central hard branch the row residual reads the parent
pivot gap and all omitted-row gaps exactly. -/
theorem schubertPieriHardStageResidual_central (hb : StrictAnti b)
    (hs : StrictMono (s b)) (hLe : ∀ i, t K hK i ≤ s b i)
    (hSep : ∀ i k, i < k → s b i < t K hK k)
    (hSurvive : b j ∈ Supported a O) (hCut : pieriCoordinateCut (Supported a O) (b j).val < l)
    (hl : l ≤ (Supported a O).card)
    (k : Fin (j.val+1)) (hc : c (.inr ()) = k) (hAlign : ∀ i, e (.inl i) = c (.inl i))
    (hUnchanged : ∀ i, i ≠ pieriTerminalPrefix j k → t K hK i = (b i).rev)
    (E : Unit ⊕ O ≃ PieriPivotGap (s b) (t K hK))
    (hE₀ : (E (.inl ())).val = (pieriTerminalPrefix j k, (b (pieriTerminalPrefix j k)).rev))
    (hE₁ : ∀ r : O, (E (.inr r)).val = (pieriTerminalPrefix j k,r.val.rev))
    (x : Params S₀ K) (u : Gaps K hK b) (y : Frames n) :
    schubertPieriHardStageResidual S₀ K hK a b j O l e c ((x,u),(y,0)) =
      (u (E (.inl ())),fun r ↦ u (E (.inr r))) := by
  let A := Shifted S₀ K hK b (x,u)
  have hPivot : A.submatrix (t K hK) id = 1 :=
    (schubertPieriHardStageColumns_normalized S₀ K hK b hs hLe hSep (x,u)).1
  have hScalar := pieriStageSquareResidual_central_eq_entry a b hb j O l hSurvive hCut hl k e c hc hAlign
    (t K hK) hUnchanged A hPivot
  have hExtra := pieriStageGraphCenter a b hb j O l hSurvive hCut hl k e c hc hAlign
    (t K hK) hUnchanged A hPivot
  dsimp only at hScalar hExtra
  apply Prod.ext
  · change pieriRowCutResidual (pieriStageSquareMatrix j c (Supported a O) b l 0 e A) 0 = _
    rw [hScalar]
    have h := shiftedColumn_pieriPivotGap S₀ K hK b (x,u) (E (.inl ()))
    simpa only [hE₀] using h
  · funext r
    change pieriStageAdditionalRead j c O A
      (pieriRowCutPolynomialKernelVector (pieriStageSquareMatrix j c (Supported a O) b l 0 e A)) r = _
    rw [hExtra.2.2]
    have h := shiftedColumn_pieriPivotGap S₀ K hK b (x,u) (E (.inr r))
    simpa only [hE₁ r] using h

end QtSelection.LR.Horn
