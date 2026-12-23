import QtSelection.LR.Horn.Spectra.SchubertMaxRowFiber

/-!
# The projection formula for a maximal-width row

The prepended-frame construction reaches every invertible second frame.
Continuity therefore supplies generic four-frame tuples on which the
equivalent triple fibres have their generic sizes.
-/

noncomputable section

open Filter Set
open scoped Matrix Topology

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev Frames (m n : ℕ) := Fin m × Fin (n+1) × Fin (n+1) → ℂ
private abbrev Square (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ

private theorem continuous_paramFrame {m : ℕ} (j : Fin m) :
    Continuous (fun x : Frames m n ↦ parameterFrameMatrix x j) :=
  continuous_matrix (fun i k ↦ continuous_apply (j,i,k))

private theorem continuousAt_prependedTripleFrames (x : Frames 4 n)
    (hG : (parameterFrameMatrix x 2).det ≠ 0)
    (hGood : frameFirstLineLastCoordinate (parameterFrameMatrix x 1) (parameterFrameMatrix x 2) ≠ 0) :
    ContinuousAt prependMaxRowTripleFrames x := by
  have hPair := ((continuous_paramFrame (n := n) (1 : Fin 4)).prodMk (continuous_paramFrame (2 : Fin 4))).continuousAt (x := x)
  have hPrep : ContinuousAt (fun z : Frames 4 n ↦ prependMaxRowFrame (parameterFrameMatrix z 1) (parameterFrameMatrix z 2)) x :=
    ContinuousAt.comp' (f := fun z : Frames 4 n ↦ (parameterFrameMatrix z 1, parameterFrameMatrix z 2))
      (g := fun z : Square n × Square n ↦ prependMaxRowFrame z.1 z.2)
      (continuousAt_prependMaxRowFrame _ _ hG hGood) hPair
  apply continuousAt_pi.mpr
  rintro ⟨j, i, k⟩
  fin_cases j
  · exact continuousAt_apply (0, i, k) x
  · exact (continuous_apply k).continuousAt.comp' ((continuous_apply i).continuousAt.comp' hPrep)
  · exact continuousAt_apply (3, i, k) x

private theorem exists_generic_prependedTripleFrames
    (f : MvPolynomial (Fin 4 × Fin (n+1) × Fin (n+1)) ℂ)
    (g : MvPolynomial (Fin 3 × Fin (n+1) × Fin (n+1)) ℂ) (hf : f ≠ 0) (hg : g ≠ 0)
    (hG : ∀ y, MvPolynomial.eval y g ≠ 0 → (parameterFrameMatrix y 1).det ≠ 0) :
    ∃ x : Frames 4 n, MvPolynomial.eval x f ≠ 0 ∧
      frameFirstLineLastCoordinate (parameterFrameMatrix x 1) (parameterFrameMatrix x 2) ≠ 0 ∧
      MvPolynomial.eval (prependMaxRowTripleFrames x) g ≠ 0 := by
  obtain ⟨y, hy⟩ := (dense_eval_ne_zero hg).nonempty
  let G := parameterFrameMatrix y 1
  have hDet := hG y hy
  obtain ⟨B, _, hGood, hPrep⟩ := exists_prependMaxRowFrame_eq G hDet
  let x : Frames 4 n := fun (j, i, k) ↦
    (![parameterFrameMatrix y 0, B, G, parameterFrameMatrix y 2] : Fin 4 → Square n) j i k
  have hxB : parameterFrameMatrix x 1 = B := rfl
  have hxG : parameterFrameMatrix x 2 = G := rfl
  have hxY : prependMaxRowTripleFrames x = y := by
    funext a
    rcases a with ⟨j, i, k⟩
    fin_cases j
    · rfl
    · change prependMaxRowFrame B G i k = G i k
      rw [hPrep]
    · rfl
  have hPair := ((continuous_paramFrame (n := n) (1 : Fin 4)).prodMk (continuous_paramFrame (2 : Fin 4))).continuousAt (x := x)
  have hDetX : (parameterFrameMatrix x 2).det ≠ 0 := by rwa [hxG]
  have hGoodX : frameFirstLineLastCoordinate (parameterFrameMatrix x 1) (parameterFrameMatrix x 2) ≠ 0 := by
    rwa [hxB, hxG]
  have hRel : ∀ᶠ z : Frames 4 n in 𝓝 x,
      frameFirstLineLastCoordinate (parameterFrameMatrix z 1) (parameterFrameMatrix z 2) ≠ 0 := by
    have hAt := ContinuousAt.comp'
      (f := fun z : Frames 4 n ↦ (parameterFrameMatrix z 1, parameterFrameMatrix z 2))
      (g := fun z : Square n × Square n ↦ frameFirstLineLastCoordinate z.1 z.2)
      (continuousAt_frameFirstLineLastCoordinate _ _ hDetX) hPair
    exact hAt.eventually_ne hGoodX
  have hTriple : ∀ᶠ z : Frames 4 n in 𝓝 x, MvPolynomial.eval (prependMaxRowTripleFrames z) g ≠ 0 := by
    have hC := MvPolynomial.continuous_eval (p := g)
    have hAt := hC.continuousAt.comp' (continuousAt_prependedTripleFrames x hDetX hGoodX)
    exact hAt.eventually_ne (by rwa [hxY])
  obtain ⟨z, hz, hRelZ, hTripleZ⟩ := (dense_eval_ne_zero hf).inter_nhds_nonempty (hRel.and hTriple)
  exact ⟨z, hz, hRelZ, hTripleZ⟩

private theorem frameDetPolynomial_ne_zero (j : Fin 3) : frameDetPolynomial (n := n+1) j ≠ 0 := by
  intro h
  let y : Frames 3 n := fun (_, i, k) ↦ (1 : Square n) i k
  have hEval : MvPolynomial.eval y (frameDetPolynomial (n := n+1) j) = 1 := by
    rw [eval_frameDetPolynomial, show parameterFrameMatrix y j = 1 from rfl, Matrix.det_one]
  simp [h] at hEval

/-- The four-flag projection formula holds for a row of the full width
of the Grassmannian rectangle. -/
theorem schubertRowProjection_max [Fintype (SchubertLabel (n+1) p)]
    (hp : p ≤ n+1) (hp₀ : 0 < p) (hq : p < n+1) (A B R C : SchubertLabel (n+1) p)
    (hR : R.val = rowShape (n+1-p)) (hD : C.val.card = A.val.card + B.val.card + R.val.card) :
    headFlagIntersectionNumber (schubertQuadrupleHeadIndices hp A B R C)
      (card_schubertQuadrupleHeadIndices hp A B R C) hp
      (schubertQuadrupleHeadIndices_degree_bound hp A B R C hD) =
      ∑ M, schubertIntersectionNumber hp B R M * schubertIntersectionNumber hp A M C := by
  classical
  let K := schubertQuadrupleHeadIndices hp A B R C
  let c := schubertIntersectionNumber hp
  have hNum (M : SchubertLabel (n+1) p) : c B R M =
      if HorizontalStrip B.val M.val ∧ M.val.card = B.val.card+(n+1-p) then 1 else 0 := by
    change schubertIntersectionNumber hp B R M = _
    rw [schubertIntersectionNumber_eq_coefficient_of_row hp hp₀ hq B R M hR, hR, coefficient_rowShape_eq_ite]
  obtain ⟨f, hf, hF⟩ := exists_card_eq_headFlagIntersectionNumber K (card_schubertQuadrupleHeadIndices hp A B R C)
    hp (schubertQuadrupleHeadIndices_degree_bound hp A B R C hD)
  by_cases hBottom : B.val.rowLen (p-1) = 0
  · obtain ⟨M, ⟨hStrip, hDeg⟩, hUnique⟩ := existsUnique_horizontalStrip_maxRow hp₀ B hBottom
    have hD₃ : C.val.card = A.val.card + M.val.card := by
      rw [hR, rowShape_card] at hD
      omega
    let L := schubertTripleHeadIndices hp A M C
    obtain ⟨g, hg, hG⟩ := exists_card_eq_headFlagIntersectionNumber L (card_schubertTripleHeadIndices hp A M C)
      hp (schubertTripleHeadIndices_degree_bound hp A M C hD₃)
    obtain ⟨x, hx, hGood, hTriple⟩ := exists_generic_prependedTripleFrames f g hf hg (fun y hy ↦ (hG y hy).1 1)
    obtain ⟨hDet, _, hCount₄⟩ := hF x hx
    have hCount₃ := (hG (prependMaxRowTripleFrames x) hTriple).2.2
    have hEq := (Nat.card_congr (maxRowFiberEquiv hp hp₀ A B R C M hR hStrip hDeg x (hDet 1) (hDet 2) hGood)).trans
      (hCount₃.trans (headFlagIntersectionNumber_schubertTriple hp A M C hD₃))
    change headFlagIntersectionNumber K _ hp _ = ∑ U, c B R U * c A U C
    rw [← hCount₄, hEq, Finset.sum_eq_single M]
    · rw [hNum M, ite_eq_left ⟨hStrip,hDeg⟩, one_mul]
    · intro N _ hN
      have hNot : ¬ (HorizontalStrip B.val N.val ∧ N.val.card = B.val.card+(n+1-p)) := fun h ↦ hN (hUnique N h)
      rw [hNum N, ite_eq_right hNot, zero_mul]
    · simp
  · let g := frameDetPolynomial (ρ := Fin 3) (n := n+1) 1
    have hg : g ≠ 0 := frameDetPolynomial_ne_zero 1
    obtain ⟨x, hx, hGood, _⟩ := exists_generic_prependedTripleFrames f g hf hg (fun y hy ↦ by
      rwa [← eval_frameDetPolynomial])
    obtain ⟨hDet, _, hCount₄⟩ := hF x hx
    let _ := isEmpty_maxRowFiber_of_bottom_pos hp hp₀ A B R C hR hBottom x (hDet 2) hGood
    change headFlagIntersectionNumber K _ hp _ = ∑ U, c B R U * c A U C
    rw [← hCount₄, Nat.card_of_isEmpty]
    symm
    apply Finset.sum_eq_zero
    intro M _
    have hNot : ¬ (HorizontalStrip B.val M.val ∧ M.val.card = B.val.card+(n+1-p)) := fun h ↦
      hBottom (((horizontalStrip_maxRow_iff hp₀ B M).mp h).1)
    rw [hNum M, ite_eq_right hNot, zero_mul]

end QtSelection.LR.Horn
