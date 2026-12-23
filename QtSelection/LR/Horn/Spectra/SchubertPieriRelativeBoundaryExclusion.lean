import QtSelection.LR.Horn.Spectra.SchubertPieriRelativeLinePolynomial

/-!
# Excluding relative Pieri boundary positions

The count of omitted equations uses only the tail at a surviving leading pivot.
A deficit in any of the retained positions can make the boundary image proper.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private theorem card_original_above_pieriWord_boundary (a b : Fin p → Fin n) (ha : StrictAnti a)
    (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b)) (i : Fin p) :
    ((Finset.univ.image a).filter fun r ↦ b i < r).card = i.val := by
  have h := card_original_pivots_in_shifted_tail a b ha hInter i
  change ((Finset.univ.image a) ∩ Finset.univ.filter (fun r : Fin n ↦ (b i).val+1 ≤ r.val)).card = i.val at h
  convert h using 1
  apply congrArg Finset.card
  ext r
  simp only [Finset.mem_filter,Finset.mem_inter,Finset.mem_univ,true_and]
  change (r ∈ Finset.univ.image a ∧ (b i).val < r.val) ↔
    (r ∈ Finset.univ.image a ∧ (b i).val+1 ≤ r.val)
  exact and_congr_right fun _ ↦ Nat.succ_le_iff.symm

/-- The omitted-row budget only uses rows above the surviving leading pivot. -/
theorem pieriRelativeBoundary_leadingBudget
    (a b c : Fin p → Fin n) (ha : StrictAnti a)
    (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b))
    (hDom : ∀ i, b i ≤ c i)
    (O : Finset (Fin n)) (hDisjoint : Disjoint (Finset.univ.image a) O)
    (i : Fin p) (hAbove : ∀ r ∈ O, b i < r) (hSurvive : c i ∉ (Finset.univ.image a) ∪ O) :
    let bound := (((Finset.univ.image a) ∪ O).filter fun r ↦ c i < r).card +
      ∑ k, ((c k).val - (b k).val)
    i.val + O.card ≤ bound ∧ (c ≠ b → i.val + O.card < bound) := by
  let S := (Finset.univ.image a) ∪ O
  let X := S.filter fun r ↦ b i < r
  let Y := S.filter fun r ↦ c i < r
  let g (k : Fin p) := (c k).val-(b k).val
  have hX : X.card = i.val+O.card := by
    change (((Finset.univ.image a) ∪ O).filter fun r ↦ b i < r).card = _
    rw [Finset.filter_union,Finset.filter_eq_self.mpr hAbove,
      Finset.card_union_of_disjoint (hDisjoint.mono_left (Finset.filter_subset _ _)),
      card_original_above_pieriWord_boundary a b ha hInter i]
  change i.val+O.card ≤ Y.card + ∑ k, g k ∧
    (c ≠ b → i.val+O.card < Y.card + ∑ k, g k)
  have hShift (k : Fin p) : g k ≤ ∑ k, g k :=
    Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
  by_cases hEq : c i = b i
  · have hYX : Y = X := by simp only [Y,X,hEq]
    rw [hYX,hX]
    refine ⟨Nat.le_add_right _ _, fun hProper ↦ ?_⟩
    have hPos : 0 < ∑ k, g k := by
      obtain ⟨k,hk⟩ : ∃ k, c k ≠ b k := by
        by_contra! he
        exact hProper (funext he)
      have hlt : b k < c k := lt_of_le_of_ne (hDom k) hk.symm
      exact (Nat.sub_pos_iff_lt.mpr hlt).trans_le (hShift k)
    omega
  · have hlt : b i < c i := lt_of_le_of_ne (hDom i) (Ne.symm hEq)
    have hSub : Y ⊆ X := by
      intro r hr
      obtain ⟨hS,hR⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨hS,hlt.trans hR⟩
    have hLost : X \ Y ⊆ Finset.Ioo (b i) (c i) := by
      intro r hr
      obtain ⟨hXr,hYr⟩ := Finset.mem_sdiff.mp hr
      obtain ⟨hS,hR⟩ := Finset.mem_filter.mp hXr
      have hle : r ≤ c i := le_of_not_gt fun hh ↦ hYr (Finset.mem_filter.mpr ⟨hS,hh⟩)
      have hn : r ≠ c i := fun he ↦ hSurvive (he ▸ hS)
      exact Finset.mem_Ioo.mpr ⟨hR,lt_of_le_of_ne hle hn⟩
    have hCard := Finset.card_le_card hLost
    rw [Finset.card_sdiff_of_subset hSub,Fin.card_Ioo,hX] at hCard
    have hShiftI := hShift i
    change (c i).val-(b i).val ≤ ∑ k, g k at hShiftI
    have hY := Finset.card_le_card hSub
    rw [hX] at hY
    change (b i).val < (c i).val at hlt
    have hStrict : i.val + O.card < Y.card + ∑ k, g k := by omega
    exact ⟨hStrict.le, fun _ ↦ hStrict⟩

/-- A relative boundary cell misses a principal open if its middle word
moves, or the total frame dimension is already strictly smaller. -/
theorem exists_principal_open_no_pieriRelativeBoundary_cell
    (S₀ : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) (hK : ∀ j, (K j).card = p)
    (a b c : Fin p → Fin n) (ha : StrictAnti a) (hc : StrictAnti c)
    (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b))
    (hDom : ∀ i, b i ≤ c i)
    (hSlots : ∀ i, (K 1).orderEmbOfFin (hK 1) i = (c i).rev)
    (O : Finset (Fin n)) (hDisjoint : Disjoint (Finset.univ.image a) O)
    (hAbove : ∀ i, c i ∉ (Finset.univ.image a) ∪ O → ∀ r ∈ O, b i < r)
    (hDimension : Fintype.card (SchubertFrameVariable S₀ K) +
      (∑ i, ((c i).val-(b i).val)) ≤ Fintype.card (Fin 3 × Fin n × Fin n) + O.card)
    (hProper : c ≠ b ∨ Fintype.card (SchubertFrameVariable S₀ K) +
      (∑ i, ((c i).val-(b i).val)) < Fintype.card (Fin 3 × Fin n × Fin n) + O.card)
    (L : ℕ) :
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧
      ∀ x : SchubertFrameVariable S₀ K → ℂ, MvPolynomial.eval (schubertFrameProjection S₀ K x) f ≠ 0 →
        let B := (schubertFrameImageColumnPolynomial S₀ K hK 1).map (MvPolynomial.eval x)
        (B.mulVecLin.range.map (pieriReverseRead n) ⊓ pieriTail ℂ n L) ⊓
          flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ = ⊥ := by
  classical
  let S := (Finset.univ.image a) ∪ O
  have hEach (i : Fin p) :
      ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧
      ∀ x : SchubertFrameVariable S₀ K → ℂ, ∀ v : Fin p → ℂ,
        c i ∉ S → (∀ k, c k ∈ S → v k = 0) →
        (∀ r ∈ S, c i < r → r ∉ Finset.univ.image c →
          MvPolynomial.eval x (schubertFrameImageColumnPolynomial S₀ K hK 1 r.rev i) =
            -(∑ k ∈ Finset.Iio i, MvPolynomial.eval x
              (schubertFrameImageColumnPolynomial S₀ K hK 1 r.rev k) * v k)) →
        MvPolynomial.eval (schubertFrameProjection S₀ K x) f = 0 := by
    by_cases hSurvive : c i ∉ S
    · obtain ⟨hBudget,hBudgetStrict⟩ :=
        pieriRelativeBoundary_leadingBudget a b c ha hInter hDom O hDisjoint i (hAbove i hSurvive) hSurvive
      have hGraph := card_pieriRelativeLineVariables_add_omitted S₀ K hK c S i hSlots hc
      have hCard : Fintype.card (PolynomialGraphVariable (pieriRelativeEliminatedVariables S₀ K hK c S i hSlots)
          (pieriRelativeFreeCoefficients c S i)) < Fintype.card (Fin 3 × Fin n × Fin n) := by
        change i.val + O.card ≤ ((S.filter fun r ↦ c i < r).card + ∑ k, ((c k).val-(b k).val)) at hBudget
        rcases hProper with hMove | hDimensionStrict
        · have hs := hBudgetStrict hMove
          change i.val + O.card < ((S.filter fun r ↦ c i < r).card + ∑ k, ((c k).val-(b k).val)) at hs
          omega
        · omega
      obtain ⟨f,hf,hEq⟩ := exists_polynomial_vanishing_on_pieriRelativeLineFrames S₀ K hK c S i hSlots hCard
      exact ⟨f,hf,fun x v _ hPiv hRows ↦ hEq x v hPiv hRows⟩
    · exact ⟨1,one_ne_zero,fun _ _ h ↦ (hSurvive h).elim⟩
  choose f hf hF using hEach
  refine ⟨∏ i, f i,Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hf i),fun x hx ↦ ?_⟩
  dsimp only
  by_contra hMeet
  let B := (schubertFrameImageColumnPolynomial S₀ K hK 1).map (MvPolynomial.eval x)
  let v (u : SchubertFreeEntry (K 1)) : SchubertFrameVariable S₀ K := Sum.inr ⟨1,Sum.inl u⟩
  have hSlotsEq : (fun i ↦ (c i).rev) = (K 1).orderEmbOfFin (hK 1) := (funext hSlots).symm
  have hNorm : B.submatrix (fun i ↦ (c i).rev) id = 1 := by
    rw [hSlotsEq]
    exact eval_schubertCellColumnPolynomial_pivot (K 1) (hK 1) v x
  have hSupp (i : Fin p) (r : Fin n) (h : (c i).rev < r) : B r i = 0 :=
    eval_schubertCellColumnPolynomial_above (K 1) (hK 1) v x i r ((hSlots i).symm ▸ h)
  obtain ⟨i,_,hSurvive,w,_,_,hPiv,hRows⟩ :=
    (pieriRelativeMeet_iff_leadingColumnEquations c hc L S B hNorm hSupp).mp hMeet
  have hz := hF i x w hSurvive hPiv hRows
  have hi : MvPolynomial.eval (schubertFrameProjection S₀ K x) (f i) ≠ 0 := by
    rw [map_prod] at hx
    exact Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i)
  exact hi hz

end QtSelection.LR.Horn
