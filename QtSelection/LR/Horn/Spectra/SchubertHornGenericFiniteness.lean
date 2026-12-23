import QtSelection.LR.Horn.Spectra.GeometricHornPieriDuality
import QtSelection.LR.Horn.Spectra.SchubertGenericFiniteness

/-!
# Generic finiteness in the upper Horn index convention

Reversing the first two frames turns their tail flags into head flags.
The upper degree equality is then exactly the expected dimension for
the three common incidence conditions.
-/

noncomputable section

open Set
open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Plane (n : ℕ) := Submodule ℂ (Fin n → ℂ)
variable {n p q : ℕ}

theorem prefix_bound_of_headBounds {a : Fin p → Fin n} (ha : StrictMono a) (M : Square n) (W : Plane n)
    (h : ∀ i : Fin p, i.val+1 ≤ Module.finrank ℂ ↥(W ⊓
      (flagCoordinateSubspace (Finset.Iic (a i))).comap M.mulVecLin))
    (k : ℕ) : ((Finset.univ.image a) ∩ spectralPrefix n k).card ≤
      Module.finrank ℂ ↥(W ⊓ (coordinateHead n k).comap M.mulVecLin) := by
  rw [card_prefix_image a ha.injective]
  let D := Finset.univ.filter fun i ↦ (a i).val < k
  change D.card ≤ _
  by_cases hD : D.Nonempty
  · let i := D.max' hD
    have hi : (a i).val < k := (Finset.mem_filter.mp (Finset.max'_mem D hD)).2
    have hCard : D.card ≤ i.val+1 := by
      have hIncl : D ⊆ Finset.Iic i := fun j hj ↦ Finset.mem_Iic.mpr (Finset.le_max' D j hj)
      simpa only [Fin.card_Iic] using Finset.card_le_card hIncl
    have hIncl : Finset.Iic (a i) ⊆ spectralPrefix n k := by
      intro j hj
      have hji : j ≤ a i := Finset.mem_Iic.mp hj
      change j.val ≤ (a i).val at hji
      exact (mem_spectralPrefix j).mpr (hji.trans_lt hi)
    exact hCard.trans ((h i).trans (Submodule.finrank_mono
      (inf_le_inf_left W (Submodule.comap_mono (flagCoordinateSubspace_mono hIncl)))))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hD, Finset.card_empty]
    exact Nat.zero_le _

theorem image_reversed_slots (e : Fin p ⊕ Fin q ≃ Fin n) :
    Finset.univ.image (fun i : Fin p ↦ (e (.inl i.rev)).rev) =
      (selectedSpectralSlots e).map Fin.revPerm.toEmbedding := by
  ext k
  rw [Finset.mem_image, Finset.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact ⟨e (.inl i.rev), (mem_selectedSpectralSlots e _).mpr ⟨i.rev, rfl⟩, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨i, rfl⟩ := (mem_selectedSpectralSlots e j).mp hj
    exact ⟨i.rev, Finset.mem_univ _, by rw [Fin.rev_rev]; rfl⟩

theorem reversedHead_comap (M : Square n) (k : Fin n) :
    (flagCoordinateSubspace (Finset.Iic k.rev)).comap (M.submatrix Fin.rev id).mulVecLin =
      (flagCoordinateSubspace (Finset.Ici k)).comap M.mulVecLin := by
  ext v
  simp only [Submodule.mem_comap, mem_flagCoordinateSubspace, Finset.mem_Iic, Finset.mem_Ici]
  have h (j : Fin n) : ((M.submatrix Fin.rev id).mulVecLin v) j = (M.mulVecLin v) j.rev := rfl
  simp only [h]
  constructor
  · intro h j hj
    have he : ¬ j.rev ≤ k.rev := fun h' ↦ hj (Fin.rev_le_rev.mp h')
    simpa only [Fin.rev_rev] using h j.rev he
  · intro h j hj
    exact h j.rev (fun h' ↦ hj (by simpa only [Fin.rev_rev] using Fin.rev_le_rev.mpr h'))

/-- Reversal of the row labels in the first two frames. -/
def hornFrameRevEquiv (n : ℕ) : Fin 3 × Fin n × Fin n ≃ Fin 3 × Fin n × Fin n where
  toFun u := (u.1, if u.1 = 2 then u.2.1 else u.2.1.rev, u.2.2)
  invFun u := (u.1, if u.1 = 2 then u.2.1 else u.2.1.rev, u.2.2)
  left_inv u := by rcases u with ⟨j,i,k⟩; by_cases h : j = 2 <;> simp [h]
  right_inv u := by rcases u with ⟨j,i,k⟩; by_cases h : j = 2 <;> simp [h]

theorem matrixFlagKernel_eq_flagCoordinateComap (S : Finset (Fin n)) (F : Square n) :
    matrixFlagKernel S F = (flagCoordinateSubspace S).comap F.mulVecLin := by
  ext v
  rw [mem_matrixFlagKernel, Submodule.mem_comap, mem_flagCoordinateSubspace]
  rfl

private theorem card_pi_map_rev (S : Finset (Fin n)) :
    (pi (S.map Fin.revPerm.toEmbedding)).card = (pi Sᶜ).card := by
  rw [pi_map_rev_eq_tau, pi_compl_eq_transpose_tau, YoungDiagram.card_transpose]

theorem prefix_bounds_of_reversedTail {e : Fin p ⊕ Fin q ≃ Fin n}
    (he : StrictMono fun i ↦ e (.inl i)) (M : Square n) (W : Plane n)
    (h : ∀ i : Fin p, p-i.val ≤ Module.finrank ℂ
      ↥(W ⊓ (flagCoordinateSubspace (Finset.Ici (e (.inl i)))).comap M.mulVecLin)) (k : ℕ) :
    ((selectedSpectralSlots e).map Fin.revPerm.toEmbedding ∩ spectralPrefix n k).card ≤
      Module.finrank ℂ ↥(W ⊓ (coordinateHead n k).comap (M.submatrix Fin.rev id).mulVecLin) := by
  rw [← image_reversed_slots]
  apply prefix_bound_of_headBounds (fun i j hij ↦ Fin.rev_lt_rev.mpr (he (Fin.rev_lt_rev.mpr hij)))
  intro i
  rw [reversedHead_comap]
  have heq : p-i.rev.val = i.val+1 := by rw [Fin.val_rev]; have := i.isLt; omega
  exact heq ▸ h i.rev

/-- The three head-index sets obtained by reading the two input flags
in reverse order. -/
def hornHeadFlagIndices (eA eB eC : Fin p ⊕ Fin q ≃ Fin n) : Fin 3 → Finset (Fin n) :=
  ![(selectedSpectralSlots eA).map Fin.revPerm.toEmbedding,
    (selectedSpectralSlots eB).map Fin.revPerm.toEmbedding, selectedSpectralSlots eC]

@[simp] theorem card_hornHeadFlagIndices (eA eB eC : Fin p ⊕ Fin q ≃ Fin n) (j : Fin 3) :
    (hornHeadFlagIndices eA eB eC j).card = p := by
  fin_cases j <;> simp [hornHeadFlagIndices]

theorem hornHeadFlagIndices_degree_bound (eA eB eC : Fin p ⊕ Fin q ≃ Fin n)
    (hDegree : (pi (selectedSpectralSlots eC)).card =
      (pi (selectedSpectralSlots eA)).card + (pi (selectedSpectralSlots eB)).card) :
    p*(n-p) + (∑ j, (pi (hornHeadFlagIndices eA eB eC j)).card) ≤
      Fintype.card (Fin 3) * (p*(n-p)) := by
  have hn : p+q = n := by simpa using Fintype.card_congr eA
  have ha := card_pi_selected_add_compl eA
  have hb := card_pi_selected_add_compl eB
  have h0 : hornHeadFlagIndices eA eB eC 0 = (selectedSpectralSlots eA).map Fin.revPerm.toEmbedding := rfl
  have h1 : hornHeadFlagIndices eA eB eC 1 = (selectedSpectralSlots eB).map Fin.revPerm.toEmbedding := rfl
  have h2 : hornHeadFlagIndices eA eB eC 2 = selectedSpectralSlots eC := rfl
  simp only [Fin.sum_univ_three, h0, h1, h2, card_pi_map_rev, Fintype.card_fin, show n-p = q by omega]
  omega

/-- In the top degree, the upper Horn incidence has a finite set of
common planes on a principal nonvanishing locus. -/
theorem exists_principal_open_finite_splitCoordinateFlagPlanes (eA eB eC : Fin p ⊕ Fin q ≃ Fin n)
    (hA : StrictMono fun i ↦ eA (.inl i)) (hB : StrictMono fun i ↦ eB (.inl i))
    (hC : StrictMono fun i ↦ eC (.inl i))
    (hDegree : (pi (selectedSpectralSlots eC)).card =
      (pi (selectedSpectralSlots eA)).card + (pi (selectedSpectralSlots eB)).card) :
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧
      ∀ x : Fin 3 × Fin n × Fin n → ℂ, MvPolynomial.eval x f ≠ 0 →
        {W : Plane n | Module.finrank ℂ W = p ∧ ∀ (j : Fin 3) (i : Fin p),
          splitCoordinateFlagDimensions p j i ≤ Module.finrank ℂ
            ↥(W ⊓ matrixFlagKernel (splitCoordinateFlagSteps eA eB eC j i) (schubertFrameMatrix x j))}.Finite := by
  have hn : p+q = n := by simpa using Fintype.card_congr eA
  have hp : p ≤ n := by omega
  obtain ⟨g, hg, hF⟩ := exists_principal_open_finite_headFlagIncidence (hornHeadFlagIndices eA eB eC)
    (card_hornHeadFlagIndices eA eB eC) hp (hornHeadFlagIndices_degree_bound eA eB eC hDegree)
  let E := hornFrameRevEquiv n
  let f := MvPolynomial.rename E g
  have hf : f ≠ 0 := fun h ↦ hg ((MvPolynomial.rename_injective E E.injective) (h.trans (map_zero _).symm))
  refine ⟨f, hf, fun x hx ↦ ?_⟩
  let y := x ∘ E
  have hy : MvPolynomial.eval y g ≠ 0 := by
    change MvPolynomial.eval x (MvPolynomial.rename E g) ≠ 0 at hx
    rwa [MvPolynomial.eval_rename] at hx
  apply (hF y hy).2.subset
  rintro W ⟨hW, hI⟩
  refine ⟨hW, fun j k _ ↦ ?_⟩
  have hFlag (j : Fin 3) (i : Fin p) := hI j i
  fin_cases j
  · apply prefix_bounds_of_reversedTail hA (schubertFrameMatrix x 0) W _ k
    intro i
    have hi := hFlag 0 i
    rw [matrixFlagKernel_eq_flagCoordinateComap] at hi
    exact hi
  · apply prefix_bounds_of_reversedTail hB (schubertFrameMatrix x 1) W _ k
    intro i
    have hi := hFlag 1 i
    rw [matrixFlagKernel_eq_flagCoordinateComap] at hi
    exact hi
  · have he : Finset.univ.image (fun i : Fin p ↦ eC (.inl i)) = selectedSpectralSlots eC := by
      ext i
      simp [mem_selectedSpectralSlots]
    change (selectedSpectralSlots eC ∩ spectralPrefix n k).card ≤ Module.finrank ℂ
      ↥(W ⊓ (coordinateHead n k).comap (schubertFrameMatrix x 2).mulVecLin)
    rw [← he]
    apply prefix_bound_of_headBounds hC (schubertFrameMatrix x 2) W _ k
    intro i
    have hi := hFlag 2 i
    rw [matrixFlagKernel_eq_flagCoordinateComap] at hi
    exact hi

end QtSelection.LR.Horn
