import QtSelection.LR.Horn.Spectra.SchubertPieriStageGapCenter
import QtSelection.LR.Horn.Spectra.SchubertPieriChildRegularity

/-!
# Polynomial equations for the relative Pieri pencil

The shifted columns, the square row equation, and the additional
reads on the graph line are polynomial functions of the cell
coordinates, the one gap entry, and the pencil parameter.
-/

noncomputable section

open Filter Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p m : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ
private abbrev Base (n : ℕ) := Frames n × ℂ

variable (S₀ : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) (hK : ∀ i, (K i).card = p)
  {S : Finset (Fin n)} (d : SchubertAdjacentPivot (K 1) S p)

private abbrev Params := SchubertFrameVariable S₀ K → ℂ
private abbrev Raw := (Params S₀ K × ℂ) × Base n
private abbrev B := schubertFrameImageColumnPolynomial S₀ K hK 1

/-- Insert the one allowed gap entry into the exact smaller columns. -/
def schubertPieriStageShiftedColumns (z : Params S₀ K × ℂ) : Matrix (Fin n) (Fin p) ℂ :=
  (B S₀ K hK).map (MvPolynomial.eval z.1) + Matrix.single (d.s d.pivot) d.pivot z.2

theorem schubertPieriStageShiftedColumns_eq_transvection (z : Params S₀ K × ℂ) :
    schubertPieriStageShiftedColumns S₀ K hK d z =
      Matrix.transvection (d.s d.pivot) (d.t d.pivot) z.2 * (B S₀ K hK).map (MvPolynomial.eval z.1) := by
  let C := (B S₀ K hK).map (MvPolynomial.eval z.1)
  have hNorm : C.submatrix d.t id = 1 := eval_schubertCellColumnPolynomial_pivot (K 1) (hK 1) _ z.1
  apply Matrix.ext
  intro r i
  change C r i + Matrix.single (d.s d.pivot) d.pivot z.2 r i =
    (Matrix.transvection (d.s d.pivot) (d.t d.pivot) z.2 * C) r i
  by_cases hr : r = d.s d.pivot
  · subst r
    rw [Matrix.transvection_mul_apply_same]
    have hv := congrFun (congrFun hNorm d.pivot) i
    change C (d.t d.pivot) i = (1 : Matrix (Fin p) (Fin p) ℂ) d.pivot i at hv
    rw [hv]
    by_cases hi : i = d.pivot
    · subst i
      simp only [Matrix.single_apply, true_and, ite_true, Matrix.one_apply_eq, mul_one]
    · rw [Matrix.single_apply,ite_eq_right (fun he ↦ hi he.2.symm),Matrix.one_apply_ne (Ne.symm hi),mul_zero]
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hr, Matrix.single_apply,
        ite_eq_right (fun he ↦ hr he.1.symm), add_zero]

theorem schubertPieriStageShiftedColumns_pivot (z : Params S₀ K × ℂ) :
    (schubertPieriStageShiftedColumns S₀ K hK d z).submatrix d.t id = 1 := by
  rw [schubertPieriStageShiftedColumns_eq_transvection,
    transvection_preserves_pivot_block d.s d.t d.pivot d.avoid_pivot]
  exact eval_schubertCellColumnPolynomial_pivot (K 1) (hK 1) _ z.1

theorem schubertPieriStageShiftedColumns_gap (z : Params S₀ K × ℂ) :
    schubertPieriStageShiftedColumns S₀ K hK d z (d.s d.pivot) d.pivot = z.2 := by
  have hZero := eval_schubertCellColumnPolynomial_above (K 1) (hK 1)
    (fun w ↦ (Sum.inr ⟨(1 : Fin 3),Sum.inl w⟩ : SchubertFrameVariable S₀ K)) z.1
    d.pivot (d.s d.pivot) d.lt_pivot
  change MvPolynomial.eval z.1 (B S₀ K hK (d.s d.pivot) d.pivot) +
    Matrix.single (d.s d.pivot) d.pivot z.2 (d.s d.pivot) d.pivot = _
  rw [show MvPolynomial.eval z.1 (B S₀ K hK (d.s d.pivot) d.pivot) = 0 from hZero,
    Matrix.single_apply, ite_eq_left ⟨rfl,rfl⟩, zero_add]

private theorem analyticAt_stageShiftedColumns_entry (q : Raw S₀ K) (r : Fin n) (i : Fin p) :
    AnalyticAt ℂ (fun z : Raw S₀ K ↦ schubertPieriStageShiftedColumns S₀ K hK d z.1 r i) q := by
  let L : Raw S₀ K →L[ℂ] (Params S₀ K × ℂ) := ContinuousLinearMap.fst ℂ _ _
  have hx (v : SchubertFrameVariable S₀ K) :
      AnalyticAt ℂ (fun z : Raw S₀ K ↦ z.1.1 v) q :=
    ((ContinuousLinearMap.proj v).comp ((ContinuousLinearMap.fst ℂ _ _).comp L)).analyticAt q
  have hz : AnalyticAt ℂ (fun z : Raw S₀ K ↦ z.1.2) q :=
    ((ContinuousLinearMap.snd ℂ _ _).comp L).analyticAt q
  have hB : AnalyticAt ℂ (fun z : Raw S₀ K ↦ MvPolynomial.eval z.1.1 (B S₀ K hK r i)) q :=
    AnalyticAt.aeval_mvPolynomial hx (B S₀ K hK r i)
  change AnalyticAt ℂ (fun z : Raw S₀ K ↦ MvPolynomial.eval z.1.1 (B S₀ K hK r i) +
    Matrix.single (d.s d.pivot) d.pivot z.1.2 r i) q
  apply hB.add
  simp only [Matrix.single_apply]
  split
  · exact hz
  · exact analyticAt_const

variable (a b : Fin p → Fin n) (j : Fin p) (O : Finset (Fin n)) (l : ℕ)
  (e : Fin m ⊕ Fin 1 ≃ Fin (j.val+1)) (c : Fin m ⊕ Unit ≃ Fin (j.val+1))

private abbrev Supported := ((Finset.univ.image a) ∪ O)ᶜ

/-- The moving square row matrix in the adjacent polynomial chart. -/
def schubertPieriStageGraphMatrix (z : Raw S₀ K) : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Unit) ℂ :=
  pieriStageSquareMatrix j c (Supported a O) b l z.2.2 e (schubertPieriStageShiftedColumns S₀ K hK d z.1)

/-- The square row equation on the candidate kernel line. -/
def schubertPieriStageGapEquation (z : Raw S₀ K) : ℂ :=
  pieriRowCutResidual (schubertPieriStageGraphMatrix S₀ K hK d a b j O l e c z) 0

/-- The additional omitted reads on the candidate kernel line. -/
def schubertPieriStageExtraEquation (z : Raw S₀ K) : O → ℂ :=
  pieriStageAdditionalRead j c O (schubertPieriStageShiftedColumns S₀ K hK d z.1)
    (pieriRowCutPolynomialKernelVector (schubertPieriStageGraphMatrix S₀ K hK d a b j O l e c z))

theorem analyticAt_schubertPieriStageGraphMatrix_entry (x : Raw S₀ K) (i : Fin m ⊕ Fin 1) (q : Fin m ⊕ Unit) :
    AnalyticAt ℂ (fun z ↦ schubertPieriStageGraphMatrix S₀ K hK d a b j O l e c z i q) x := by
  let L : Raw S₀ K →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ (Frames n) ℂ).comp (ContinuousLinearMap.snd ℂ _ _)
  let r := (b (pieriTerminalPrefix j (e i))).rev
  let k := pieriTerminalPrefix j (c q)
  simp only [schubertPieriStageGraphMatrix,pieriStageSquareMatrix,Matrix.submatrix_apply,id_eq,Matrix.mul_apply]
  apply Finset.analyticAt_fun_sum
  intro u _
  have hR := (analyticAt_pieriTerminalHeadGauge (Supported a O) (b j) l x.2.2 r u).compContinuousLinearMap
    (u := L) (x := x)
  exact hR.mul (analyticAt_stageShiftedColumns_entry S₀ K hK d x u k)

theorem analyticAt_schubertPieriStageGapEquation (x : Raw S₀ K) :
    AnalyticAt ℂ (schubertPieriStageGapEquation S₀ K hK d a b j O l e c) x :=
  (analyticAt_pi_iff.mp (analyticAt_pieriRowCutResidual _ x
    (analyticAt_schubertPieriStageGraphMatrix_entry S₀ K hK d a b j O l e c x))) 0

theorem analyticAt_schubertPieriStageExtraEquation (x : Raw S₀ K) :
    AnalyticAt ℂ (schubertPieriStageExtraEquation S₀ K hK d a b j O l e c) x := by
  let M := schubertPieriStageGraphMatrix S₀ K hK d a b j O l e c
  have hGraphVector : AnalyticAt ℂ (fun z : Raw S₀ K ↦ pieriRowCutPolynomialKernelVector (M z)) x :=
    analyticAt_pieriRowCutPolynomialKernelVector M x
      (analyticAt_schubertPieriStageGraphMatrix_entry S₀ K hK d a b j O l e c x)
  have hGraph (i : Fin m ⊕ Unit) : AnalyticAt ℂ (fun z : Raw S₀ K ↦ pieriRowCutPolynomialKernelVector (M z) i) x :=
    (analyticAt_pi_iff.mp hGraphVector) i
  apply analyticAt_pi_iff.mpr
  intro r
  have hEq (z : Raw S₀ K) : schubertPieriStageExtraEquation S₀ K hK d a b j O l e c z r =
      (pieriStageColumns j c (schubertPieriStageShiftedColumns S₀ K hK d z.1) *ᵥ
        pieriRowCutPolynomialKernelVector (M z)) r.val.rev := rfl
  simp only [hEq,Matrix.mulVec,dotProduct]
  exact Finset.analyticAt_fun_sum _ (fun i _ ↦
    (analyticAt_stageShiftedColumns_entry S₀ K hK d x r.val.rev (pieriTerminalPrefix j (c i))).mul (hGraph i))

end QtSelection.LR.Horn
