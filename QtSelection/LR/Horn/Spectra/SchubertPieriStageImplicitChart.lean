import QtSelection.LR.Horn.Spectra.SchubertPieriStagePolynomial

/-!
# Local inverse of the intermediate Pieri equations

The added scalar residual is the gap coordinate at the special
parameter. The other equations restrict to the child's augmented
frame projection. Its regularity therefore gives a local inverse of
the intermediate polynomial section.
-/

noncomputable section

open Filter Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p m : ℕ}

private abbrev FrameIndex (n : ℕ) := Fin 3 × Fin n × Fin n
private abbrev Frames (n : ℕ) := FrameIndex n → ℂ
private abbrev Base (n : ℕ) := Frames n × ℂ

variable (S₀ : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) (hK : ∀ i, (K i).card = p)
  {S : Finset (Fin n)} (d : SchubertAdjacentPivot (K 1) S p)

private abbrev Params := SchubertFrameVariable S₀ K → ℂ
private abbrev Raw := (Params S₀ K × ℂ) × Base n
private abbrev FEquation := schubertChevalleyFrameEquation (schubertFrameParameterPolynomial S₀ K) (1 : Fin 3)
  (d.s d.pivot) (d.t d.pivot) (Prod.fst : Base n → Frames n)

private theorem analyticAt_stageFrameEquation (q : Raw S₀ K) :
    AnalyticAt ℂ (FEquation S₀ K d) q := by
  let P := schubertFrameParameterPolynomial S₀ K
  let L : Raw S₀ K →L[ℂ] (Params S₀ K × ℂ) := ContinuousLinearMap.fst ℂ _ _
  have hx (v : SchubertFrameVariable S₀ K) :
      AnalyticAt ℂ (fun z : Raw S₀ K ↦ z.1.1 v) q :=
    ((ContinuousLinearMap.proj v).comp ((ContinuousLinearMap.fst ℂ _ _).comp L)).analyticAt q
  have hz : AnalyticAt ℂ (fun z : Raw S₀ K ↦ z.1.2) q :=
    ((ContinuousLinearMap.snd ℂ _ _).comp L).analyticAt q
  have hP (i : FrameIndex n) : AnalyticAt ℂ (fun z : Raw S₀ K ↦ MvPolynomial.eval z.1.1 (P i)) q :=
    AnalyticAt.aeval_mvPolynomial hx (P i)
  apply AnalyticAt.sub
  · apply analyticAt_pi_iff.mpr
    intro i
    simp only [schubertChevalleyFrameProjection]
    split
    · change AnalyticAt ℂ (fun z : Raw S₀ K ↦
        (Matrix.transvection (d.s d.pivot) (d.t d.pivot) z.1.2 *
          (Matrix.of fun u v ↦ MvPolynomial.eval z.1.1 (P (i.1,u,v)))) i.2.1 i.2.2) q
      simp only [Matrix.mul_apply, Matrix.of_apply]
      apply Finset.analyticAt_fun_sum
      intro k _
      apply AnalyticAt.mul _ (hP (i.1,k,i.2.2))
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
      apply analyticAt_const.add
      split
      · exact hz
      · exact analyticAt_const
    · exact hP i
  · exact ((ContinuousLinearMap.fst ℂ (Frames n) ℂ).comp (ContinuousLinearMap.snd ℂ _ _)).analyticAt q

variable (a b : Fin p → Fin n) (j : Fin p) (O : Finset (Fin n)) (l : ℕ)
  (e : Fin m ⊕ Fin 1 ≃ Fin (j.val+1)) (c : Fin m ⊕ Unit ≃ Fin (j.val+1))

private abbrev Supported := ((Finset.univ.image a) ∪ O)ᶜ
private abbrev GapEq := schubertPieriStageGapEquation S₀ K hK d a b j O l e c
private abbrev ExtraEq := schubertPieriStageExtraEquation S₀ K hK d a b j O l e c

private def retainedEquation (z : Raw S₀ K) : Frames n × (O → ℂ) :=
  (FEquation S₀ K d z, ExtraEq S₀ K hK d a b j O l e c z)

/-- The polynomial section encoding all intermediate row equations. -/
abbrev SchubertPieriStageAnalyticIncidence :=
  transverseSectionSet (retainedEquation S₀ K hK d a b j O l e c) (GapEq S₀ K hK d a b j O l e c) 0

/-- Central equations read the gap and the child's omitted rows
in the same normalized column. -/
theorem schubertPieriStageEquations_central (hb : StrictAnti b)
    (hSlots : ∀ i, d.s i = (b i).rev) (k : Fin (j.val+1)) (hk : pieriTerminalPrefix j k = d.pivot)
    (hc : c (.inr ()) = k) (hAlign : ∀ i, e (.inl i) = c (.inl i))
    (hSurvive : b j ∈ Supported a O) (hCut : pieriCoordinateCut (Supported a O) (b j).val < l)
    (hl : l ≤ (Supported a O).card)
    (x : Params S₀ K) (g : ℂ) (y : Frames n) :
    GapEq S₀ K hK d a b j O l e c ((x,g),(y,0)) = g ∧
      ExtraEq S₀ K hK d a b j O l e c ((x,0),(y,0)) =
        (schubertPieriChildProjection S₀ K hK d.pivot O x).2 := by
  have hUnchanged (i : Fin p) (hi : i ≠ pieriTerminalPrefix j k) : d.t i = (b i).rev :=
    (d.unchanged i (hk ▸ hi)).symm.trans (hSlots i)
  let B := schubertPieriStageShiftedColumns S₀ K hK d
  have hPivot (u : Params S₀ K × ℂ) : (B u).submatrix d.t id = 1 :=
    schubertPieriStageShiftedColumns_pivot S₀ K hK d u
  have hScalar := pieriStageSquareResidual_central_eq_entry a b hb j O l hSurvive hCut hl k e c hc hAlign
    d.t hUnchanged (B (x,g)) (hPivot (x,g))
  have hExtra := pieriStageGraphCenter a b hb j O l hSurvive hCut hl k e c hc hAlign
    d.t hUnchanged (B (x,0)) (hPivot (x,0))
  dsimp only at hScalar hExtra
  constructor
  · change pieriRowCutResidual (pieriStageSquareMatrix j c (Supported a O) b l 0 e (B (x,g))) 0 = _
    rw [hScalar,hk,← hSlots]
    exact schubertPieriStageShiftedColumns_gap S₀ K hK d (x,g)
  · change pieriStageAdditionalRead j c O (B (x,0))
        (pieriRowCutPolynomialKernelVector (pieriStageSquareMatrix j c (Supported a O) b l 0 e (B (x,0)))) = _
    rw [hExtra.2.2,hk]
    funext r
    simp only [B,schubertPieriStageShiftedColumns,Matrix.single_zero,add_zero]
    rfl

/-- The intermediate polynomial section is regular at every solution
with regular retained child equations. -/
theorem exists_openPartialHomeomorph_schubertPieriStageAnalyticIncidence
    (hb : StrictAnti b) (hSlots : ∀ i, d.s i = (b i).rev)
    (k : Fin (j.val+1)) (hk : pieriTerminalPrefix j k = d.pivot)
    (hc : c (.inr ()) = k) (hAlign : ∀ i, e (.inl i) = c (.inl i))
    (hSurvive : b j ∈ Supported a O) (hCut : pieriCoordinateCut (Supported a O) (b j).val < l)
    (hl : l ≤ (Supported a O).card)
    (x : Params S₀ K) (y : Frames n)
    (hAt : schubertPieriChildProjection S₀ K hK d.pivot O x = (y,0))
    (D : Params S₀ K ≃L[ℂ] (Frames n × (O → ℂ)))
    (hD : HasStrictFDerivAt (schubertPieriChildProjection S₀ K hK d.pivot O)
      (D : Params S₀ K →L[ℂ] (Frames n × (O → ℂ))) x) :
    let Cut := SchubertPieriStageAnalyticIncidence S₀ K hK d a b j O l e c
    ∃ U : OpenPartialHomeomorph Cut (Base n),
      (∃ z : Cut, z.val = ((x,0),(y,0)) ∧ z ∈ U.source) ∧
      (U : Cut → Base n) = fun z ↦ z.val.2 := by
  dsimp only
  let G := retainedEquation S₀ K hK d a b j O l e c
  let H := GapEq S₀ K hK d a b j O l e c
  have hG (z : Raw S₀ K) : AnalyticAt ℂ G z :=
    (analyticAt_stageFrameEquation S₀ K d z).prod
      (analyticAt_schubertPieriStageExtraEquation S₀ K hK d a b j O l e c z)
  have hH := analyticAt_schubertPieriStageGapEquation S₀ K hK d a b j O l e c ((x,0),(y,0))
  have hCentral (u : Params S₀ K) (g : ℂ) :=
    schubertPieriStageEquations_central S₀ K hK d a b j O l e c hb hSlots k hk hc hAlign hSurvive hCut hl u g y
  have hOrdinary (u : Params S₀ K) :
      G ((u,0),(y,0)) = schubertPieriChildProjection S₀ K hK d.pivot O u - (y,0) := by
    apply Prod.ext
    · change schubertChevalleyFrameProjection (schubertFrameParameterPolynomial S₀ K) 1
        (d.s d.pivot) (d.t d.pivot) (u,0) - y = schubertFrameProjection S₀ K u - y
      exact congrArg (fun z : Frames n ↦ z - y)
        (schubertChevalleyFrameProjection_zero (schubertFrameParameterPolynomial S₀ K) 1
          (d.s d.pivot) (d.t d.pivot) u)
    · change ExtraEq S₀ K hK d a b j O l e c ((u,0),(y,0)) =
        (schubertPieriChildProjection S₀ K hK d.pivot O u).2 - 0
      rw [sub_zero]
      exact (hCentral u 0).2
  have hLeft : HasStrictFDerivAt (fun u ↦ G ((u,0),(y,0))) (D : Params S₀ K →L[ℂ] _) x :=
    (hD.sub_const (y,0)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (hOrdinary u).symm)
  obtain ⟨V,hV,hVeq⟩ := exists_openPartialHomeomorph_transverseSectionMap G H x (y,0)
    _ _ (hG _).hasStrictFDerivAt hH.hasStrictFDerivAt D hLeft 1 one_ne_zero
    (Eventually.of_forall fun u ↦ (hCentral u 0).1)
    (Eventually.of_forall fun g ↦ (hCentral x g).1.trans (one_mul g).symm)
  have hG₀ : G ((x,0),(y,0)) = 0 := by rw [hOrdinary,hAt,sub_self]
  let z : transverseSectionSet G H 0 := ⟨((x,0),(y,0)),hG₀,(hCentral x 0).1⟩
  obtain ⟨U,hU,hEq⟩ := exists_openPartialHomeomorph_transverseSection G H 0 z V hV hVeq
  exact ⟨U,⟨z,rfl,hU⟩,hEq⟩

end QtSelection.LR.Horn
