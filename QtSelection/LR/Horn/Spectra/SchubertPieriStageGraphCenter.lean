import QtSelection.LR.Horn.Spectra.SchubertPieriStageGraphChart

/-!
# The graph line at the central Pieri successor

Put the changed pivot last on both sides of the square row system.
At the special parameter its upper block is the identity, so the
candidate line is the changed normalized column and the extra row
equations reduce to its omitted coordinates.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p m : ℕ}

/-- Row and column orders moving a specified square-matrix index last. -/
theorem exists_pieriStageBlockOrders (k : Fin (m+1)) :
    ∃ e : Fin m ⊕ Fin 1 ≃ Fin (m+1), ∃ c : Fin m ⊕ Unit ≃ Fin (m+1),
      c (.inr ()) = k ∧ ∀ i, e (.inl i) = c (.inl i) := by
  let e := finSumFinEquiv.trans (Equiv.swap (Fin.last m) k)
  let c := (Equiv.sumCongr (Equiv.refl (Fin m)) finOneEquiv.symm).trans e
  refine ⟨e,c,?_,fun _ ↦ rfl⟩
  have h0 : finOneEquiv.symm () = (0 : Fin 1) := Subsingleton.elim _ _
  have hLast : finSumFinEquiv (Sum.inr (0 : Fin 1)) = Fin.last m := by
    have h := finSumFinEquiv.apply_symm_apply (Fin.last m)
    rwa [finSumFinEquiv_symm_last] at h
  change Equiv.swap (Fin.last m) k (finSumFinEquiv (Sum.inr (finOneEquiv.symm ()))) = k
  rw [h0,hLast,Equiv.swap_apply_left]

/-- The central normalized block is the identity with zero right-hand
column, and the extra equations evaluate on the changed column. -/
theorem pieriStageGraphCenter
    (a b : Fin p → Fin n) (hb : StrictAnti b) (j : Fin p) (O : Finset (Fin n)) (l : ℕ)
    (hSurvive : b j ∈ ((Finset.univ.image a) ∪ O)ᶜ)
    (hCut : pieriCoordinateCut ((Finset.univ.image a) ∪ O)ᶜ (b j).val < l)
    (hl : l ≤ (((Finset.univ.image a) ∪ O)ᶜ).card)
    (k : Fin (j.val+1)) (e : Fin m ⊕ Fin 1 ≃ Fin (j.val+1)) (c : Fin m ⊕ Unit ≃ Fin (j.val+1))
    (hc : c (.inr ()) = k) (hAlign : ∀ i, e (.inl i) = c (.inl i))
    (t : Fin p → Fin n) (hUnchanged : ∀ i, i ≠ pieriTerminalPrefix j k → t i = (b i).rev)
    (A : Matrix (Fin n) (Fin p) ℂ) (hA : A.submatrix t id = 1) :
    let M := pieriStageSquareMatrix j c ((Finset.univ.image a) ∪ O)ᶜ b l 0 e A
    M.toBlocks₁₁ = 1 ∧ (M.toBlocks₁₂ · ()) = 0 ∧
      pieriStageAdditionalRead j c O A (pieriRowCutPolynomialKernelVector M) =
        fun r ↦ A r.val.rev (pieriTerminalPrefix j k) := by
  dsimp only
  let S := ((Finset.univ.image a) ∪ O)ᶜ
  let P := pieriTerminalPrefix j
  let M := pieriStageSquareMatrix j c S b l 0 e A
  have hGauge : pieriTerminalHeadGauge S (b j) l 0 = 1 :=
    pieriTerminalHeadGauge_zero S b hb.injective j l hSurvive hCut hl
  have hIndex : Function.Injective (P ∘ c) := (injective_pieriTerminalPrefix j).comp c.injective
  have hRow (i : Fin m) : (b (P (e (.inl i)))).rev = t (P (c (.inl i))) := by
    rw [hAlign i]
    symm
    apply hUnchanged
    intro h
    have he : (Sum.inl i : Fin m ⊕ Unit) = .inr () := hIndex (by simpa only [Function.comp_apply, hc] using h)
    cases he
  have hEntry (i : Fin m) (q : Fin m ⊕ Unit) :
      M (.inl i) q = (1 : Matrix (Fin p) (Fin p) ℂ) (P (c (.inl i))) (P (c q)) := by
    change ((pieriTerminalHeadGauge S (b j) l 0 * pieriStageColumns j c A).submatrix
      (fun i ↦ (b (P (e i))).rev) id) (.inl i) q = _
    rw [hGauge,Matrix.one_mul]
    change A ((b (P (e (.inl i)))).rev) (P (c q)) = _
    rw [hRow]
    exact congrFun (congrFun hA (P (c (.inl i)))) (P (c q))
  have hTop : M.toBlocks₁₁ = 1 := by
    apply Matrix.ext
    intro i q
    change M (.inl i) (.inl q) = _
    rw [hEntry]
    by_cases h : i = q
    · subst q
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
    · have h' : P (c (.inl i)) ≠ P (c (.inl q)) := fun he ↦ h (Sum.inl.inj (hIndex he))
      rw [Matrix.one_apply_ne h', Matrix.one_apply_ne h]
  have hRight : (M.toBlocks₁₂ · ()) = 0 := by
    funext i
    change M (.inl i) (.inr ()) = _
    rw [hEntry]
    have h' : P (c (.inl i)) ≠ P (c (.inr ())) := by
      intro he
      have h : (Sum.inl i : Fin m ⊕ Unit) = .inr () := hIndex he
      cases h
    rw [Matrix.one_apply_ne h', Pi.zero_apply]
  refine ⟨hTop,hRight,?_⟩
  rw [pieriRowCutPolynomialKernelVector_eq_single_of_normalized M hTop hRight]
  funext r
  change (pieriStageColumns j c A *ᵥ Pi.single (.inr ()) 1) r.val.rev = _
  rw [Matrix.mulVec_single_one]
  change A r.val.rev (P (c (.inr ()))) = _
  rw [hc]

end QtSelection.LR.Horn
