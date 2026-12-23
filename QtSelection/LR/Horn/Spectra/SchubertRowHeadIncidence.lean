import QtSelection.LR.Horn.Spectra.SchubertIntersectionDuality

/-!
# The single subspace condition for a row Schubert index

In the head convention, the row condition of size `d` asks the plane to
meet the subspace of dimension `n-p+1-d`. All the other inequalities in
that head flag follow from the dimensions of the intersecting subspaces.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p d : ℕ}

/-- For an invertible frame the weak head incidence of an input row is
precisely the single nonzero intersection condition used in the Pieri
degeneration. -/
theorem rowHeadIncidence_iff (hp : p ≤ n) (hp₀ : 0 < p) (R : SchubertLabel n p)
    (hR : R.val = rowShape d) (W : Submodule ℂ (Fin n → ℂ)) (hW : Module.finrank ℂ W = p)
    (F : Matrix (Fin n) (Fin n) ℂ) (hF : F.det ≠ 0) :
    (∀ k ≤ n, (schubertLabelSlots hp (schubertLabelDual hp R) ∩ spectralPrefix n k).card ≤
      Module.finrank ℂ ↥(W ⊓ (coordinateHead n k).comap F.mulVecLin)) ↔
    W ⊓ (coordinateHead n (n-p+1-d)).comap F.mulVecLin ≠ ⊥ := by
  let I := schubertLabelSlots hp R
  let e := orderedSplit I p (n-p) (card_schubertLabelSlots hp R) (by
    rw [Finset.card_compl, Fintype.card_fin, card_schubertLabelSlots])
  let a (i : Fin p) : Fin n := (e (.inl i.rev)).rev
  have hStrict : StrictMono fun i ↦ e (.inl i) := strictMono_orderedSplit_inl _ _ _
  have ha : StrictMono a := fun i j hij ↦ Fin.rev_lt_rev.mpr (hStrict (Fin.rev_lt_rev.mpr hij))
  have hSlots : Finset.univ.image a = schubertLabelSlots hp (schubertLabelDual hp R) := by
    rw [show Finset.univ.image a = _ from image_reversed_slots e, schubertLabelSlots_dual,
        show selectedSpectralSlots e = I from selectedSpectralSlots_orderedSplit _ _ _]
  have hRowDegree : d ≤ n-p := by
    have hw := R.property.2
    simpa [hR, rowShape_rowLen] using hw
  have hRowI : pi I = rowShape d := (pi_schubertLabelSlots hp R).trans hR
  have hPos (i : Fin p) : (a i).val = n-p+i.val - (if i.val = 0 then d else 0) := by
    have hi := row_slots_of_pi_eq_rowShape I (card_schubertLabelSlots hp R) hRowI i.rev
    rw [Fin.rev_rev, Fin.val_rev] at hi
    change (e (.inl i.rev)).val = p-(i.val+1) + (if i.val = 0 then d else 0) at hi
    change (e (.inl i.rev)).rev.val = _
    rw [Fin.val_rev, hi]
    have hil := i.isLt
    split_ifs <;> omega
  let z : Fin p := ⟨0, hp₀⟩
  let s := n-p+1-d
  have hz : (a z).val + 1 = s := by
    rw [hPos]
    change n-p+0 - (if 0 = 0 then d else 0) + 1 = s
    simp [s]
    omega
  have hs : s ≤ n := hz ▸ Nat.succ_le_of_lt (a z).isLt
  have hImageZ : a z ∈ Finset.univ.image a ∩ spectralPrefix n s :=
    Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem a (Finset.mem_univ z),
      (mem_spectralPrefix _).mpr (by omega)⟩
  have hFinrank : W ⊓ (coordinateHead n s).comap F.mulVecLin ≠ ⊥ ↔
      Module.finrank ℂ ↥(W ⊓ (coordinateHead n s).comap F.mulVecLin) ≠ 0 :=
    not_congr Submodule.finrank_eq_zero.symm
  rw [← hSlots, hFinrank]
  constructor
  · intro h
    have hCount : 0 < (Finset.univ.image a ∩ spectralPrefix n s).card :=
      Finset.card_pos.mpr ⟨a z, hImageZ⟩
    exact (hCount.trans_le (h s hs)).ne'
  · intro h k _
    apply prefix_bound_of_headBounds ha F W _ k
    intro i
    rw [← coordinateHead_eq_Iic]
    by_cases hi : i.val = 0
    · have hi' : i = z := Fin.ext hi
      subst i
      rw [hz]
      exact Nat.pos_of_ne_zero h
    · let b := (a i).val+1
      have hb : b ≤ n := Nat.succ_le_of_lt (a i).isLt
      have hB : b = n-p+i.val+1 := by simp [b, hPos, hi]
      have hMap : Module.finrank ℂ (W.map F.mulVecLin) = p :=
        ((Submodule.equivMapOfInjective _ (Matrix.mulVec_injective_of_det_ne_zero hF) W).finrank_eq).symm.trans hW
      have hDim := Submodule.finrank_sup_add_finrank_inf_eq (W.map F.mulVecLin) (coordinateHead n b)
      rw [hMap, finrank_coordinateHead b hb] at hDim
      have hSup := Submodule.finrank_le (W.map F.mulVecLin ⊔ coordinateHead n b)
      rw [Module.finrank_fin_fun] at hSup
      rw [finrank_inf_comap_frame_of_det F hF]
      change i.val+1 ≤ Module.finrank ℂ ↥(W.map F.mulVecLin ⊓ coordinateHead n b)
      omega

/-- The zero-row head condition holds for every plane and every invertible frame. -/
theorem zeroRowHeadIncidence (hp : p ≤ n) (hp₀ : 0 < p) (R : SchubertLabel n p)
    (hR : R.val = rowShape 0) (W : Submodule ℂ (Fin n → ℂ)) (hW : Module.finrank ℂ W = p)
    (F : Matrix (Fin n) (Fin n) ℂ) (hF : F.det ≠ 0) :
    ∀ k ≤ n, (schubertLabelSlots hp (schubertLabelDual hp R) ∩ spectralPrefix n k).card ≤
      Module.finrank ℂ ↥(W ⊓ (coordinateHead n k).comap F.mulVecLin) := by
  apply (rowHeadIncidence_iff hp hp₀ R hR W hW F hF).mpr
  rw [Nat.sub_zero]
  let b := n-p+1
  have hb : b ≤ n := by omega
  have hDim := Submodule.finrank_sup_add_finrank_inf_eq (W.map F.mulVecLin) (coordinateHead n b)
  have hMap : Module.finrank ℂ (W.map F.mulVecLin) = p :=
    ((Submodule.equivMapOfInjective _ (Matrix.mulVec_injective_of_det_ne_zero hF) W).finrank_eq).symm.trans hW
  rw [hMap, finrank_coordinateHead b hb] at hDim
  have hSup := Submodule.finrank_le (W.map F.mulVecLin ⊔ coordinateHead n b)
  rw [Module.finrank_fin_fun] at hSup
  change W ⊓ (coordinateHead n b).comap F.mulVecLin ≠ ⊥
  intro hZero
  have hRank : Module.finrank ℂ ↥(W ⊓ (coordinateHead n b).comap F.mulVecLin) = 0 :=
    Submodule.finrank_eq_zero.mpr hZero
  rw [finrank_inf_comap_frame_of_det F hF] at hRank
  omega

end QtSelection.LR.Horn
