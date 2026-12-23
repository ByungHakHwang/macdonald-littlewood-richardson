import QtSelection.LR.Horn.Spectra.SchubertPieriStageRead
import QtSelection.LR.Horn.Spectra.SchubertPieriGraphLineConstraints

/-!
# Graph-line chart for an intermediate Pieri stage

A square matrix cuts out the candidate pencil line in the normalized
prefix columns. On the open block chart the remaining omitted rows
impose equations on its polynomial representative.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p m : ℕ}

private abbrev Rows (m : ℕ) := Fin m ⊕ Fin 1
private abbrev Cols (m : ℕ) := Fin m ⊕ Unit

variable (j : Fin p) (c : Cols m ≃ Fin (j.val+1))

/-- The normalized prefix columns in the graph-line column order. -/
def pieriStageColumns (A : Matrix (Fin n) (Fin p) ℂ) : Matrix (Fin n) (Cols m) ℂ :=
  A.submatrix id (pieriTerminalPrefix j ∘ c)

/-- The square relative pencil equations in the block chart's order. -/
def pieriStageSquareMatrix (S : Finset (Fin n)) (b : Fin p → Fin n) (l : ℕ) (u : ℂ)
    (e : Rows m ≃ Fin (j.val+1)) (A : Matrix (Fin n) (Fin p) ℂ) :
    Matrix (Rows m) (Cols m) ℂ :=
  (pieriTerminalHeadGauge S (b j) l u * pieriStageColumns j c A).submatrix
    (fun i ↦ (b (pieriTerminalPrefix j (e i))).rev) id

/-- Read the extra omitted coordinates from a prefix coefficient vector. -/
def pieriStageAdditionalRead (O : Finset (Fin n)) (A : Matrix (Fin n) (Fin p) ℂ) :
    (Cols m → ℂ) →ₗ[ℂ] (O → ℂ) :=
  LinearMap.pi fun r ↦ (LinearMap.proj r.val).comp
    ((pieriReverseRead n).comp (pieriStageColumns j c A).mulVecLin)

/-- A nonterminal pencil intersection is equivalent to the square
residual and the extra omitted equations evaluated on its graph line. -/
theorem pieriStageMeet_iff_rowResidual_and_additionalRead
    (a b : Fin p → Fin n) (ha : StrictAnti a) (hb : StrictAnti b)
    (hBefore : ∀ i < j, b i = a i) (hShift : a j < b j)
    (O : Finset (Fin n)) (l : ℕ) (u : ℂ)
    (e : Rows m ≃ Fin (j.val+1)) (t : Fin p → Fin n)
    (ht : ∀ i, j < i → t i = (b i).rev)
    (A : Matrix (Fin n) (Fin p) ℂ) (hA : A.submatrix t id = 1)
    (hSupp : ∀ i r, (b i).rev < r → A r i = 0)
    (hBlock : (pieriStageSquareMatrix j c ((Finset.univ.image a) ∪ O)ᶜ b l u e A).toBlocks₁₁.det ≠ 0) :
    let S := ((Finset.univ.image a) ∪ O)ᶜ
    let M := pieriStageSquareMatrix j c S b l u e A
    A.mulVecLin.range.map (pieriReverseRead n) ⊓ coordinatePieriSection S (pieriCoordinateCut S (b j).val) l u ≠ ⊥ ↔
      pieriRowCutResidual M = 0 ∧ pieriStageAdditionalRead j c O A (pieriRowCutPolynomialKernelVector M) = 0 := by
  dsimp only
  let S := ((Finset.univ.image a) ∪ O)ᶜ
  let k := pieriTerminalPrefix j
  let j' := Fin.last j.val
  let B := pieriStageColumns j c A
  let B' := A.submatrix id k
  let R := pieriTerminalHeadGauge S (b j) l u
  let M := pieriStageSquareMatrix j c S b l u e A
  let Q := coordinatePieriSection S (pieriCoordinateCut S (b j).val) l u
  let f : (Cols m → ℂ) →ₗ[ℂ] (Fin n → ℂ) := (pieriReverseRead n).comp B.mulVecLin
  have hB : B = B'.submatrix id c := rfl
  have hRange : B.mulVecLin.range = B'.mulVecLin.range := by
    rw [hB,range_mulVecLin_submatrix_id_colEquiv]
  have hCut : A.mulVecLin.range.map (pieriReverseRead n) ⊓ pieriTail ℂ n (b j).val = f.range := by
    rw [pieriReverseRange_inf_tail_eq_prefixRange b hb j t ht A hA hSupp, LinearMap.range_comp, hRange]
  have hMeet : A.mulVecLin.range.map (pieriReverseRead n) ⊓ Q = f.range ⊓ Q := by
    rw [← hCut, inf_assoc, inf_eq_right.mpr (coordinatePieriSection_le_tail S _ l u)]
  have hInjB' : Function.Injective B'.mulVecLin := by
    intro v w h
    funext i
    have hNorm := submatrix_pieriTerminalPrefix_normalized t j A hA
    have hRead := normalized_matrix_mulVec_read (t ∘ k) B' hNorm
    exact (hRead v i).symm.trans ((congrFun h _).trans (hRead w i))
  have hInjB : Function.Injective B.mulVecLin := by
    intro v w h
    change B *ᵥ v = B *ᵥ w at h
    rw [hB, Matrix.submatrix_mulVec_equiv, Matrix.submatrix_mulVec_equiv] at h
    have he := hInjB' h
    funext i
    simpa using congrFun he (c i)
  have hReverse : Function.Injective (pieriReverseRead n) := by
    intro x y h
    funext i
    simpa only [pieriReverseRead_apply, Fin.rev_rev] using congrFun h i.rev
  have hInj : Function.Injective f := hReverse.comp hInjB
  have hRow (v : Cols m → ℂ) :
      M *ᵥ v = (pieriTerminalSectionRead S (b ∘ k) j' l u (f v)) ∘ e := by
    change ((R * B).submatrix (fun i ↦ (b (k (e i))).rev) (Equiv.refl (Cols m))) *ᵥ v = _
    rw [Matrix.submatrix_mulVec_equiv]
    change ((R * B) *ᵥ v) ∘ (fun i ↦ (b (k (e i))).rev) = _
    rw [← Matrix.mulVec_mulVec]
    have h := pieriTerminalHeadGauge_mulVec_read S (b ∘ k)
      (hb.injective.comp (injective_pieriTerminalPrefix j)) j' l u (B *ᵥ v)
    have hj : k j' = j := pieriTerminalPrefix_last j
    rw [Function.comp_apply, hj] at h
    exact congrArg (fun w : Fin (j.val+1) → ℂ ↦ w ∘ e) h
  have hMem (v : Cols m → ℂ) :
      f v ∈ Q ↔ M *ᵥ v = 0 ∧ pieriStageAdditionalRead j c O A v = 0 := by
    have hTail : f v ∈ pieriTail ℂ n (b j).val := by
      have hf : f v ∈ f.range := LinearMap.mem_range_self f v
      rw [← hCut] at hf
      exact hf.2
    have hStep := mem_coordinatePieriSection_iff_stageRead_eq_zero a b ha j hBefore hShift O l u _ hTail
    dsimp only at hStep
    rw [hStep, hRow]
    apply and_congr
    · constructor
      · intro h
        rw [h]
        rfl
      · intro h
        funext i
        simpa only [Function.comp_apply, Equiv.apply_symm_apply, Pi.zero_apply] using congrFun h (e.symm i)
    · constructor
      · intro h
        funext r
        exact h r.val r.property
      · intro h r hr
        exact congrFun h ⟨r,hr⟩
  change A.mulVecLin.range.map (pieriReverseRead n) ⊓ Q ≠ ⊥ ↔
    pieriRowCutResidual M = 0 ∧ pieriStageAdditionalRead j c O A (pieriRowCutPolynomialKernelVector M) = 0
  rw [hMeet, ← exists_ne_zero_pieriRowCutKernel_and_extra_iff M hBlock, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x,⟨⟨v,rfl⟩,hx⟩,hne⟩
    refine ⟨v, ?_, (hMem v).mp hx⟩
    intro h
    apply hne
    rw [h,map_zero]
  · rintro ⟨v,hv,he⟩
    refine ⟨f v,⟨LinearMap.mem_range_self f v,(hMem v).mpr he⟩,?_⟩
    intro h
    apply hv (hInj ?_)
    rw [map_zero]
    exact h

end QtSelection.LR.Horn
