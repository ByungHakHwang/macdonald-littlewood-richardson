import QtSelection.LR.Horn.Spectra.SchubertEnumerationBridge
import QtSelection.LR.Horn.Spectra.SchubertHeadFlagCount

/-!
# Generic Schubert intersection counts for upper Horn indices

The reversal of the two tail flags preserves the set of common planes
and transports the generic cardinality in the head convention to the
upper Horn convention.
-/

noncomputable section

open Set
open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Plane (n : ℕ) := Submodule ℂ (Fin n → ℂ)
variable {n p q : ℕ}

private theorem headBounds_of_prefix {a : Fin p → Fin n} (ha : StrictMono a) (M : Square n) (W : Plane n)
    (h : ∀ k ≤ n, ((Finset.univ.image a) ∩ spectralPrefix n k).card ≤ Module.finrank ℂ
      ↥(W ⊓ (coordinateHead n k).comap M.mulVecLin)) :
    ∀ i : Fin p, i.val+1 ≤ Module.finrank ℂ ↥(W ⊓
      (flagCoordinateSubspace (Finset.Iic (a i))).comap M.mulVecLin) := by
  intro i
  let k := (a i).val+1
  have hSet : (Finset.univ.filter fun j ↦ (a j).val < k) = Finset.Iic i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    change (a j).val < (a i).val+1 ↔ j ≤ i
    rw [Nat.lt_succ_iff]
    exact ha.le_iff_le
  have hStep : coordinateHead n k = flagCoordinateSubspace (Finset.Iic (a i)) := by
    change flagCoordinateSubspace (spectralPrefix n k) = _
    apply congrArg flagCoordinateSubspace
    ext j
    rw [mem_spectralPrefix, Finset.mem_Iic]
    exact Nat.lt_succ_iff
  have hi := h k ((a i).isLt)
  rw [card_prefix_image a ha.injective, hSet, Fin.card_Iic, hStep] at hi
  exact hi

private theorem tailBounds_of_reversed_prefix {e : Fin p ⊕ Fin q ≃ Fin n}
    (he : StrictMono fun i ↦ e (.inl i)) (M : Square n) (W : Plane n)
    (h : ∀ k ≤ n, ((selectedSpectralSlots e).map Fin.revPerm.toEmbedding ∩ spectralPrefix n k).card ≤
      Module.finrank ℂ ↥(W ⊓ (coordinateHead n k).comap (M.submatrix Fin.rev id).mulVecLin)) :
    ∀ i : Fin p, p-i.val ≤ Module.finrank ℂ
      ↥(W ⊓ (flagCoordinateSubspace (Finset.Ici (e (.inl i)))).comap M.mulVecLin) := by
  let a (i : Fin p) := (e (.inl i.rev)).rev
  have ha : StrictMono a := fun i j hij ↦ Fin.rev_lt_rev.mpr (he (Fin.rev_lt_rev.mpr hij))
  have h' := headBounds_of_prefix ha (M.submatrix Fin.rev id) W (by
    intro k hk
    rw [show Finset.univ.image a = _ from image_reversed_slots e]
    exact h k hk)
  intro i
  have hi := h' i.rev
  change i.rev.val+1 ≤ Module.finrank ℂ
    ↥(W ⊓ (flagCoordinateSubspace (Finset.Iic (e (.inl i.rev.rev)).rev)).comap
      (M.submatrix Fin.rev id).mulVecLin) at hi
  rw [Fin.rev_rev, reversedHead_comap] at hi
  have heq : p-i.val = i.rev.val+1 := by rw [Fin.val_rev]; have := i.isLt; omega
  rwa [heq]

private theorem selectedSpectralSlots_eq_image (e : Fin p ⊕ Fin q ≃ Fin n) :
    selectedSpectralSlots e = Finset.univ.image (fun i : Fin p ↦ e (.inl i)) := by
  ext i
  simp [mem_selectedSpectralSlots]

/-- Reversing the first two inverse frames gives an equivalence of the
entire fibres, not just of their nonemptiness. -/
def splitMatrixFlagPlanesEquivHead (eA eB eC : Fin p ⊕ Fin q ≃ Fin n)
    (hA : StrictMono fun i ↦ eA (.inl i)) (hB : StrictMono fun i ↦ eB (.inl i))
    (hC : StrictMono fun i ↦ eC (.inl i)) (x : Fin 3 × Fin n × Fin n → ℂ) :
    splitMatrixFlagPlanes eA eB eC x ≃
      HeadFlagIncidenceFiber (hornHeadFlagIndices eA eB eC) p (x ∘ hornFrameRevEquiv n) := by
  let y := x ∘ hornFrameRevEquiv n
  let K := hornHeadFlagIndices eA eB eC
  have hIff (W : Plane n) : W ∈ splitMatrixFlagPlanes eA eB eC x ↔
      Module.finrank ℂ W = p ∧ (∀ j k, k ≤ n → (K j ∩ spectralPrefix n k).card ≤
        Module.finrank ℂ ↥(W ⊓ (coordinateHead n k).comap (parameterFrameMatrix y j).mulVecLin)) := by
    constructor
    · rintro ⟨hW, hInc⟩
      refine ⟨hW, fun j k _ ↦ ?_⟩
      fin_cases j
      · apply prefix_bounds_of_reversedTail hA (schubertFrameMatrix x 0) W _ k
        intro i
        have hi := hInc 0 i
        rw [matrixFlagKernel_eq_flagCoordinateComap] at hi
        exact hi
      · apply prefix_bounds_of_reversedTail hB (schubertFrameMatrix x 1) W _ k
        intro i
        have hi := hInc 1 i
        rw [matrixFlagKernel_eq_flagCoordinateComap] at hi
        exact hi
      · change (selectedSpectralSlots eC ∩ spectralPrefix n k).card ≤ Module.finrank ℂ
          ↥(W ⊓ (coordinateHead n k).comap (schubertFrameMatrix x 2).mulVecLin)
        rw [selectedSpectralSlots_eq_image]
        apply prefix_bound_of_headBounds hC (schubertFrameMatrix x 2) W _ k
        intro i
        have hi := hInc 2 i
        rw [matrixFlagKernel_eq_flagCoordinateComap] at hi
        exact hi
    · rintro ⟨hW, h⟩
      refine ⟨hW, fun j i ↦ ?_⟩
      rw [matrixFlagKernel_eq_flagCoordinateComap]
      fin_cases j
      · exact tailBounds_of_reversed_prefix hA (schubertFrameMatrix x 0) W (h 0) i
      · exact tailBounds_of_reversed_prefix hB (schubertFrameMatrix x 1) W (h 1) i
      · apply headBounds_of_prefix hC (schubertFrameMatrix x 2) W _ i
        intro k hk
        rw [← selectedSpectralSlots_eq_image]
        exact h 2 k hk
  exact Equiv.subtypeEquivRight hIff

/-- The actual upper Horn incidences admit a generic finite intersection
number in the expected degree. -/
theorem exists_principal_open_const_card_splitMatrixFlagPlanes (eA eB eC : Fin p ⊕ Fin q ≃ Fin n)
    (hA : StrictMono fun i ↦ eA (.inl i)) (hB : StrictMono fun i ↦ eB (.inl i))
    (hC : StrictMono fun i ↦ eC (.inl i))
    (hD : (pi (selectedSpectralSlots eC)).card =
      (pi (selectedSpectralSlots eA)).card + (pi (selectedSpectralSlots eB)).card) :
    ∃ (f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ) (m : ℕ), f ≠ 0 ∧
      ∀ x : Fin 3 × Fin n × Fin n → ℂ, MvPolynomial.eval x f ≠ 0 →
        Finite (splitMatrixFlagPlanes eA eB eC x) ∧ Nat.card (splitMatrixFlagPlanes eA eB eC x) = m := by
  have hDim : p+q = n := by simpa using Fintype.card_congr eA
  obtain ⟨g, m, hg, hF⟩ := exists_principal_open_const_card_headFlagIncidence (hornHeadFlagIndices eA eB eC)
    (card_hornHeadFlagIndices eA eB eC) (by omega) (hornHeadFlagIndices_degree_bound eA eB eC hD)
  let E := hornFrameRevEquiv n
  let f := MvPolynomial.rename E g
  have hf : f ≠ 0 := fun h ↦ hg ((MvPolynomial.rename_injective E E.injective) (h.trans (map_zero _).symm))
  refine ⟨f, m, hf, fun x hx ↦ ?_⟩
  let y := x ∘ E
  have hy : MvPolynomial.eval y g ≠ 0 := by
    change MvPolynomial.eval x (MvPolynomial.rename E g) ≠ 0 at hx
    rwa [MvPolynomial.eval_rename] at hx
  obtain ⟨_, hFin, hCard⟩ := hF y hy
  let _ : Finite (HeadFlagIncidenceFiber (hornHeadFlagIndices eA eB eC) p y) := hFin
  let e := splitMatrixFlagPlanesEquivHead eA eB eC hA hB hC x
  exact ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).trans hCard⟩

end QtSelection.LR.Horn
