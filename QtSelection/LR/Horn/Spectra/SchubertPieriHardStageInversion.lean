import QtSelection.LR.Horn.Spectra.SchubertPieriHardStageSection

/-!
# Local inversion at a hard successor

The ordinary exact frame Jacobian and the independent hard pivot-gap
reads give the strict inverse function theorem for the full pencil.
-/

noncomputable section

open Filter Set Topology

namespace QtSelection.LR.Horn

variable {n p m : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ
private abbrev Base (n : ℕ) := Frames n × ℂ

private def gapReadEquiv {ι : Type*} [Fintype ι] (O : Finset (Fin n)) (E : Unit ⊕ O ≃ ι) :
    (ι → ℂ) ≃L[ℂ] (ℂ × (O → ℂ)) :=
  (ContinuousLinearEquiv.piCongrLeft (R := ℂ) (fun _ : Unit ⊕ O ↦ ℂ) E.symm).trans
    ((LinearEquiv.sumArrowLequivProdArrow Unit O ℂ ℂ).toContinuousLinearEquiv.trans
      ((ContinuousLinearEquiv.funUnique Unit ℂ ℂ).prodCongr (ContinuousLinearEquiv.refl ℂ (O → ℂ))))

private theorem gapReadEquiv_apply {ι : Type*} [Fintype ι] (O : Finset (Fin n)) (E : Unit ⊕ O ≃ ι) (u : ι → ℂ) :
    gapReadEquiv O E u = (u (E (.inl ())),fun r ↦ u (E (.inr r))) := by
  ext
  · change Equiv.piCongrLeft (fun _ : Unit ⊕ O ↦ ℂ) E.symm u (.inl ()) = _
    simp only [Equiv.piCongrLeft_apply,eq_rec_constant,Equiv.symm_symm]
  · change Equiv.piCongrLeft (fun _ : Unit ⊕ O ↦ ℂ) E.symm u (.inr _) = _
    simp only [Equiv.piCongrLeft_apply,eq_rec_constant,Equiv.symm_symm]

/-- The full parameter projection is locally invertible at an exact hard
successor with regular ordinary frame equations. -/
theorem exists_openPartialHomeomorph_schubertPieriHardStageAnalyticIncidence
    (S₀ : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) (hK : ∀ i, (K i).card = p)
    (a b : Fin p → Fin n) (j : Fin p) (O : Finset (Fin n)) (l : ℕ)
    (e : Fin m ⊕ Fin 1 ≃ Fin (j.val+1)) (c : Fin m ⊕ Unit ≃ Fin (j.val+1))
    (hb : StrictAnti b)
    (hLe : ∀ i, (K 1).orderEmbOfFin (hK 1) i ≤ (b i).rev)
    (hSep : ∀ i k, i < k → (b i).rev < (K 1).orderEmbOfFin (hK 1) k)
    (hSurvive : b j ∈ ((Finset.univ.image a) ∪ O)ᶜ)
    (hCut : pieriCoordinateCut ((Finset.univ.image a) ∪ O)ᶜ (b j).val < l)
    (hl : l ≤ (((Finset.univ.image a) ∪ O)ᶜ).card)
    (k : Fin (j.val+1)) (hc : c (.inr ()) = k) (hAlign : ∀ i, e (.inl i) = c (.inl i))
    (hUnchanged : ∀ i, i ≠ pieriTerminalPrefix j k → (K 1).orderEmbOfFin (hK 1) i = (b i).rev)
    (E : Unit ⊕ O ≃ PieriPivotGap (fun i ↦ (b i).rev) ((K 1).orderEmbOfFin (hK 1)))
    (hE₀ : (E (.inl ())).val = (pieriTerminalPrefix j k, (b (pieriTerminalPrefix j k)).rev))
    (hE₁ : ∀ r : O, (E (.inr r)).val = (pieriTerminalPrefix j k,r.val.rev))
    (x : SchubertFrameVariable S₀ K → ℂ) (y : Frames n) (hAt : schubertFrameProjection S₀ K x = y)
    (D : (SchubertFrameVariable S₀ K → ℂ) ≃L[ℂ] Frames n)
    (hD : HasStrictFDerivAt (schubertFrameProjection S₀ K)
      (D : (SchubertFrameVariable S₀ K → ℂ) →L[ℂ] Frames n) x) :
    let Z := SchubertPieriHardStageAnalyticIncidence S₀ K hK a b j O l e c
    ∃ U : OpenPartialHomeomorph Z (Base n),
      (∃ z : Z, z.val = ((x,0),(y,0)) ∧ z ∈ U.source) ∧
      (U : Z → Base n) = fun w ↦ w.val.2 := by
  dsimp only
  let s (i : Fin p) := (b i).rev
  let t := (K 1).orderEmbOfFin (hK 1)
  let H := schubertPieriHardStageResidual S₀ K hK a b j O l e c
  let C := gapReadEquiv O E
  have hs : StrictMono s := fun _ _ hi ↦ Fin.rev_lt_rev.mpr (hb hi)
  have hCentral (v : SchubertFrameVariable S₀ K → ℂ) (u : PieriPivotGap s t → ℂ) :
      H ((v,u),(y,0)) = C u :=
    (schubertPieriHardStageResidual_central S₀ K hK a b j O l e c hb hs hLe hSep
      hSurvive hCut hl k hc hAlign hUnchanged E hE₀ hE₁ v u y).trans (gapReadEquiv_apply O E u).symm
  have hLeft : HasStrictFDerivAt (fun v ↦ H ((v,0),(y,0)))
      (0 : (SchubertFrameVariable S₀ K → ℂ) →L[ℂ] (ℂ × (O → ℂ))) x :=
    (hasStrictFDerivAt_const (0 : ℂ × (O → ℂ)) x).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ ((hCentral v 0).trans (map_zero C)).symm)
  have hRight : HasStrictFDerivAt (fun u ↦ H ((x,u),(y,0)))
      (C : (PieriPivotGap s t → ℂ) →L[ℂ] (ℂ × (O → ℂ))) 0 :=
    C.toContinuousLinearMap.hasStrictFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (hCentral x u).symm)
  have hProj : AnalyticAt ℂ (Prod.fst : Base n → Frames n) (y,0) :=
    (ContinuousLinearMap.fst ℂ (Frames n) ℂ).analyticAt _
  exact exists_openPartialHomeomorph_schubertPieriGapSection (schubertFrameParameterPolynomial S₀ K) 1 s t
    Prod.fst (y,0) hProj x hAt.symm D hD H (analyticAt_schubertPieriHardStageResidual S₀ K hK a b j O l e c _)
    ((hCentral x 0).trans (map_zero C)) C hLeft hRight

end QtSelection.LR.Horn
