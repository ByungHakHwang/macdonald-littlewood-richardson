import QtSelection.LR.Horn.Spectra.SchubertPieriInitialResidual
import QtSelection.LR.Horn.Spectra.SchubertPieriStagePolynomial
import QtSelection.LR.Horn.Spectra.SchubertChevalleyRelativeCut

/-!
# Local equations at the first Pieri specialization

The changed pivot supplies one scalar equation. The other omitted
rows restrict to the augmented projection of the exact relative
child, so its invertible derivative gives a local inverse.
-/

noncomputable section

open Filter Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p m d : ℕ}

private abbrev Frames (k n : ℕ) := Fin k × Fin n × Fin n → ℂ

variable (S₀ : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) (hK : ∀ i, (K i).card = p)
  {S : Finset (Fin n)} (t : SchubertAdjacentPivot (K 1) S p)

private abbrev Params := SchubertFrameVariable S₀ K → ℂ
private abbrev Raw := (Params S₀ K × ℂ) × Frames 4 n

private abbrev FrameEquation := schubertChevalleyFrameEquation (schubertFrameParameterPolynomial S₀ K) 1
  (t.s t.pivot) (t.t t.pivot) (chevalleyDropRowFrame (n := n))

private theorem analyticAt_initialFrameEquation (z : Raw S₀ K) :
    AnalyticAt ℂ (FrameEquation S₀ K t) z := by
  let P := schubertFrameParameterPolynomial S₀ K
  let L : Raw S₀ K →L[ℂ] (Params S₀ K × ℂ) := ContinuousLinearMap.fst ℂ _ _
  have hx (v : SchubertFrameVariable S₀ K) :
      AnalyticAt ℂ (fun q : Raw S₀ K ↦ q.1.1 v) z :=
    ((ContinuousLinearMap.proj v).comp ((ContinuousLinearMap.fst ℂ _ _).comp L)).analyticAt z
  have hGap : AnalyticAt ℂ (fun q : Raw S₀ K ↦ q.1.2) z :=
    ((ContinuousLinearMap.snd ℂ _ _).comp L).analyticAt z
  have hP (i : Fin 3 × Fin n × Fin n) : AnalyticAt ℂ (fun q : Raw S₀ K ↦ MvPolynomial.eval q.1.1 (P i)) z :=
    AnalyticAt.aeval_mvPolynomial hx (P i)
  apply AnalyticAt.sub
  · apply analyticAt_pi_iff.mpr
    intro i
    simp only [schubertChevalleyFrameProjection]
    split
    · change AnalyticAt ℂ (fun q : Raw S₀ K ↦
        (Matrix.transvection (t.s t.pivot) (t.t t.pivot) q.1.2 *
          (Matrix.of fun u v ↦ MvPolynomial.eval q.1.1 (P (i.1,u,v)))) i.2.1 i.2.2) z
      simp only [Matrix.mul_apply, Matrix.of_apply]
      apply Finset.analyticAt_fun_sum
      intro k _
      apply AnalyticAt.mul _ (hP (i.1,k,i.2.2))
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
      apply analyticAt_const.add
      split
      · exact hGap
      · exact analyticAt_const
    · exact hP i
  · exact (analyticAt_chevalleyDropRowFrame z.2).compContinuousLinearMap
      (u := ContinuousLinearMap.snd ℂ _ _) (x := z)

variable (e : Fin m ⊕ Fin d ≃ PieriOmittedRow n (n-p+1-d)) (c : Fin m ⊕ Unit ≃ Fin p)

/-- The full omitted row matrix for the actual initial row frame. -/
def schubertPieriInitialRowMatrix (z : Raw S₀ K) : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Unit) ℂ :=
  pieriRowCutMatrix e c (parameterFrameMatrix z.2 1) (parameterFrameMatrix z.2 2)
    (schubertPieriStageShiftedColumns S₀ K hK t z.1)

private theorem analyticAt_initialRowMatrix_entry (z : Raw S₀ K) (i : Fin m ⊕ Fin d) (j : Fin m ⊕ Unit) :
    AnalyticAt ℂ (fun w : Raw S₀ K ↦ schubertPieriInitialRowMatrix S₀ K hK t e c w i j) z := by
  apply analyticAt_pieriRowCutMatrix_entry
  · intro i j
    exact ((ContinuousLinearMap.proj (1,i,j)).comp (ContinuousLinearMap.snd ℂ _ _)).analyticAt z
  · intro i j
    exact ((ContinuousLinearMap.proj (2,i,j)).comp (ContinuousLinearMap.snd ℂ _ _)).analyticAt z
  · intro i j
    let L : Raw S₀ K →L[ℂ] (Params S₀ K × ℂ) := ContinuousLinearMap.fst ℂ _ _
    have hx (v : SchubertFrameVariable S₀ K) :
        AnalyticAt ℂ (fun q : Raw S₀ K ↦ q.1.1 v) z :=
      ((ContinuousLinearMap.proj v).comp ((ContinuousLinearMap.fst ℂ _ _).comp L)).analyticAt z
    have hg : AnalyticAt ℂ (fun q : Raw S₀ K ↦ q.1.2) z :=
      ((ContinuousLinearMap.snd ℂ _ _).comp L).analyticAt z
    change AnalyticAt ℂ (fun q : Raw S₀ K ↦
      MvPolynomial.eval q.1.1 (schubertFrameImageColumnPolynomial S₀ K hK 1 i j) +
      Matrix.single (t.s t.pivot) t.pivot q.1.2 i j) z
    apply (AnalyticAt.aeval_mvPolynomial hx (schubertFrameImageColumnPolynomial S₀ K hK 1 i j)).add
    simp only [Matrix.single_apply]
    split
    · exact hg
    · exact analyticAt_const

private theorem analyticAt_initialRowResidual (z : Raw S₀ K) :
    AnalyticAt ℂ (fun w : Raw S₀ K ↦ pieriRowCutResidual (schubertPieriInitialRowMatrix S₀ K hK t e c w)) z :=
  analyticAt_pieriRowCutResidual _ z (analyticAt_initialRowMatrix_entry S₀ K hK t e c z)

/-- The region where the leading square block of the row matrix is invertible is open. -/
theorem isOpen_schubertPieriInitialRowPivot :
    IsOpen {z : Raw S₀ K | (schubertPieriInitialRowMatrix S₀ K hK t e c z).toBlocks₁₁.det ≠ 0} := by
  apply isOpen_ne.preimage
  exact continuous_iff_continuousAt.mpr (fun z ↦
    (analyticAt_pieriRowCutPivotDet _ z (analyticAt_initialRowMatrix_entry S₀ K hK t e c z)).continuousAt)

/-- The simultaneous relative frame equations and vector residual. -/
abbrev SchubertPieriInitialAnalyticIncidence :=
  vectorTransverseSectionSet (FrameEquation S₀ K t)
    (fun z ↦ pieriRowCutResidual (schubertPieriInitialRowMatrix S₀ K hK t e c z)) 0

/-- At a regular exact relative child, the full moving row residual
has a local inverse over all four frames. -/
theorem exists_openPartialHomeomorph_schubertPieriInitialAnalyticIncidence
    (O : Finset (Fin n)) (b : Unit ⊕ O ≃ Fin d) (σ : Equiv.Perm (Fin n))
    (hc : c (.inr ()) = t.pivot)
    (hAlign : ∀ i : Fin m, σ (e (.inl i)).val = t.t (c (.inl i)))
    (hGap : σ (e (.inr (b (.inl ())))).val = t.s t.pivot)
    (hExtra : ∀ r : O, σ (e (.inr (b (.inr r)))).val = r.val.rev)
    (x : Params S₀ K) (y : Frames 4 n)
    (hInv : (parameterFrameMatrix y 1).det ≠ 0)
    (hPerm : parameterFrameMatrix y 2 = σ.permMatrix ℂ * parameterFrameMatrix y 1)
    (hAt : schubertPieriChildProjection S₀ K hK t.pivot O x = (chevalleyDropRowFrame y,0))
    (D : Params S₀ K ≃L[ℂ] (Frames 3 n × (O → ℂ)))
    (hD : HasStrictFDerivAt (schubertPieriChildProjection S₀ K hK t.pivot O)
      (D : Params S₀ K →L[ℂ] (Frames 3 n × (O → ℂ))) x) :
    let Cut := SchubertPieriInitialAnalyticIncidence S₀ K hK t e c
    ∃ U : OpenPartialHomeomorph Cut (Frames 4 n),
      (∃ z : Cut, z.val = ((x,0),y) ∧ z ∈ U.source) ∧
      (U : Cut → Frames 4 n) = fun z ↦ z.val.2 := by
  dsimp only
  let R (z : Raw S₀ K) := pieriRowCutResidual (schubertPieriInitialRowMatrix S₀ K hK t e c z)
  let normalization := (parameterFrameMatrix y 1).det ^ (m+1)
  have hNormalization : normalization ≠ 0 := pow_ne_zero _ hInv
  let G (z : Raw S₀ K) := (FrameEquation S₀ K t z, fun r : O ↦ normalization⁻¹ * R z (b (.inr r)))
  let H (z : Raw S₀ K) := normalization⁻¹ * R z (b (.inl ()))
  have hR (u : Params S₀ K) (g : ℂ) (i : Fin d) :
      normalization⁻¹ * R ((u,g),y) i =
        schubertPieriStageShiftedColumns S₀ K hK t (u,g) (σ (e (.inr i)).val) t.pivot := by
    have he := (pieri_initial_row_residual_at_permutedFrame e c σ (parameterFrameMatrix y 1)
      (schubertPieriStageShiftedColumns S₀ K hK t (u,g)) t.t
      (schubertPieriStageShiftedColumns_pivot S₀ K hK t (u,g)) hAlign).2
    have h := congrFun he i
    change (pieriRowCutResidual (pieriRowCutMatrix e c (parameterFrameMatrix y 1)
      (σ.permMatrix ℂ * parameterFrameMatrix y 1) (schubertPieriStageShiftedColumns S₀ K hK t (u,g)))) i =
      normalization * schubertPieriStageShiftedColumns S₀ K hK t (u,g) (σ (e (.inr i)).val) (c (.inr ())) at h
    change normalization⁻¹ * (pieriRowCutResidual (pieriRowCutMatrix e c (parameterFrameMatrix y 1)
      (parameterFrameMatrix y 2) (schubertPieriStageShiftedColumns S₀ K hK t (u,g)))) i = _
    rw [hPerm,h,hc,← mul_assoc,inv_mul_cancel₀ hNormalization,one_mul]
  have hGapAt (u : Params S₀ K) (g : ℂ) : H ((u,g),y) = g := by
    unfold H
    rw [hR,hGap]
    exact schubertPieriStageShiftedColumns_gap S₀ K hK t (u,g)
  have hOrdinary (u : Params S₀ K) :
      G ((u,0),y) = schubertPieriChildProjection S₀ K hK t.pivot O u - (chevalleyDropRowFrame y,0) := by
    apply Prod.ext
    · change schubertChevalleyFrameProjection (schubertFrameParameterPolynomial S₀ K) 1
        (t.s t.pivot) (t.t t.pivot) (u,0) - chevalleyDropRowFrame y =
      schubertFrameProjection S₀ K u - chevalleyDropRowFrame y
      rw [schubertChevalleyFrameProjection_zero]
      rfl
    · funext r
      change normalization⁻¹ * R ((u,0),y) (b (.inr r)) = (schubertPieriChildProjection S₀ K hK t.pivot O u).2 r - 0
      rw [hR,hExtra,sub_zero]
      simp only [schubertPieriStageShiftedColumns,Matrix.single_zero,add_zero]
      rfl
  have hLeft : HasStrictFDerivAt (fun u ↦ G ((u,0),y)) (D : Params S₀ K →L[ℂ] _) x :=
    (hD.sub_const (chevalleyDropRowFrame y,0)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (hOrdinary u).symm)
  let z₀ : Raw S₀ K := ((x,0),y)
  have hA : AnalyticAt ℂ R z₀ := analyticAt_initialRowResidual S₀ K hK t e c z₀
  have hCoord (i : Fin d) : AnalyticAt ℂ (fun z : Raw S₀ K ↦ normalization⁻¹ * R z i) z₀ :=
    analyticAt_const.mul (analyticAt_pi_iff.mp hA i)
  have hAG : AnalyticAt ℂ G z₀ := (analyticAt_initialFrameEquation S₀ K t z₀).prod
    (analyticAt_pi_iff.mpr fun r ↦ hCoord (b (.inr r)))
  have hAH : AnalyticAt ℂ H z₀ := hCoord (b (.inl ()))
  obtain ⟨V,hV,hVeq⟩ := exists_openPartialHomeomorph_transverseSectionMap G H x y
    _ _ hAG.hasStrictFDerivAt hAH.hasStrictFDerivAt D hLeft 1 one_ne_zero
    (Eventually.of_forall fun u ↦ hGapAt u 0)
    (Eventually.of_forall fun g ↦ (hGapAt x g).trans (one_mul g).symm)
  have hG₀ : G z₀ = 0 := by
    change G ((x,0),y) = 0
    rw [hOrdinary,hAt,sub_self]
  let w : transverseSectionSet G H 0 := ⟨z₀,hG₀,hGapAt x 0⟩
  obtain ⟨U,hU,hEq⟩ := exists_openPartialHomeomorph_transverseSection G H 0 w V hV hVeq
  have hSet : SchubertPieriInitialAnalyticIncidence S₀ K hK t e c = transverseSectionSet G H 0 := by
    ext z
    change (FrameEquation S₀ K t z = 0 ∧ R z = 0) ↔ G z = 0 ∧ H z = 0
    constructor
    · rintro ⟨hf,hr⟩
      simp [G,H,hf,hr]
      rfl
    · rintro ⟨hg,hh⟩
      refine ⟨congrArg Prod.fst hg,?_⟩
      funext i
      obtain ⟨j,rfl⟩ := b.surjective i
      rcases j with ⟨⟩ | r
      · exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero hNormalization)
      · have hr := congrFun (congrArg Prod.snd hg) r
        exact (mul_eq_zero.mp hr).resolve_left (inv_ne_zero hNormalization)
  rw [hSet]
  exact ⟨U,⟨w,rfl,hU⟩,hEq⟩

end QtSelection.LR.Horn
