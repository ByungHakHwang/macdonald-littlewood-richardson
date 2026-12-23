import QtSelection.LR.Horn.Spectra.SchubertPieriInitialFirstBranch
import QtSelection.LR.Horn.Spectra.SchubertPieriTailHead

/-!
# The first branch of a relative Pieri successor

Before saturation, the omitted rows start directly above the original
first pivot. A branch changing that pivot absorbs the relative line
condition into a single stronger Schubert tail bound.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- Replace the first tail position by the position past the omitted rows. -/
def pieriHardFirstWord (b : Fin p → Fin n) (z : Fin p) (q : ℕ)
    (hFit : (b z).val + q + 1 < n) : Fin p → Fin n :=
  Function.update b z ⟨(b z).val + q + 1, hFit⟩

@[simp] theorem pieriHardFirstWord_self (b : Fin p → Fin n) (z : Fin p) (q : ℕ)
    (hFit : (b z).val + q + 1 < n) :
    (pieriHardFirstWord b z q hFit z).val = (b z).val + q + 1 := by
  simp [pieriHardFirstWord]

theorem pieriHardFirstWord_of_ne (b : Fin p → Fin n) {z i : Fin p} (q : ℕ)
    (hFit : (b z).val + q + 1 < n) (hi : i ≠ z) :
    pieriHardFirstWord b z q hFit i = b i := by
  simp [pieriHardFirstWord, hi]

theorem le_pieriHardFirstWord (b : Fin p → Fin n) (z : Fin p) (q : ℕ)
    (hFit : (b z).val + q + 1 < n) (i : Fin p) : b i ≤ pieriHardFirstWord b z q hFit i := by
  by_cases hi : i = z
  · subst i
    show (b z).val ≤ (pieriHardFirstWord b z q hFit z).val
    rw [pieriHardFirstWord_self]
    omega
  · rw [pieriHardFirstWord_of_ne b q hFit hi]

/-- Enlarging the first pivot by the entire omitted interval preserves
interlacing and makes it the first changed position. -/
theorem pieriInterlacing_hardFirstWord (a b : Fin p → Fin n) (z : Fin p)
    (hz : z.val = 0) (q : ℕ) (hFit : (b z).val + q + 1 < n)
    (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b)) :
    PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ pieriHardFirstWord b z q hFit) ∧
      FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ pieriHardFirstWord b z q hFit) z := by
  have hFirst (i : Fin p) (hi : i < z) : False := by
    omega
  refine ⟨⟨fun i ↦ (hInter.1 i).trans (le_pieriHardFirstWord b z q hFit i), ?_⟩, ?_, ?_⟩
  · intro i k hik
    have hk : k ≠ z := fun h ↦ hFirst i (h ▸ hik)
    simpa only [Function.comp_apply, pieriHardFirstWord_of_ne b q hFit hk] using hInter.2 i k hik
  · have h := hInter.1 z
    simp only [Function.comp_apply, pieriHardFirstWord_self] at h ⊢
    omega
  · intro i hi
    exact (hFirst i hi).elim

/-- Deleting the original pivots and a consecutive interval above the
greatest pivot leaves precisely the tail beyond that interval. -/
theorem pieriTail_inf_omittedRows_eq_hardFirstTail
    (a b : Fin p → Fin n) (ha : StrictAnti a) (z : Fin p) (hz : z.val = 0) (hHead : b z = a z)
    (O : Finset (Fin n))
    (hO : ∀ i : Fin n, i ∈ O ↔ a z < i ∧ i.val ≤ (a z).val + O.card) :
    pieriTail ℂ n ((b z).val+1) ⊓ flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ =
      pieriTail ℂ n ((b z).val + O.card + 1) := by
  rw [hHead]
  apply pieriTail_inf_coordinateComplement_eq_tail_of_cut _ (by omega)
  · intro i hi hCut
    exact Finset.mem_union_right _ ((hO i).mpr ⟨show (a z).val < i.val from by omega, by omega⟩)
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      have hzj : z ≤ j := show z.val ≤ j.val from by omega
      have hle : (a j).val ≤ (a z).val := ha.antitone hzj
      omega
    · have hle := ((hO i).mp hi).2
      omega

/-- The first successor's weak rank conditions and relative line
condition reduce to the hard word's ordinary weak rank conditions. -/
theorem pieri_stage_firstBranch_iff_hardTailBounds
    (a b : Fin p → Fin n) (ha : StrictAnti a) (z j : Fin p) (hz : z.val = 0) (hzj : z < j)
    (hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b) j)
    (O : Finset (Fin n)) (hO : ∀ i : Fin n, i ∈ O ↔ a z < i ∧ i.val ≤ (a z).val + O.card)
    (hFit : (b z).val + O.card + 1 < n) (W : Submodule ℂ (Fin n → ℂ)) :
    ((∀ i : Fin p, i.val+1 ≤ Module.finrank ℂ
      ↥(W ⊓ pieriTail ℂ n (pieriIncrement (Fin.val ∘ b) z i))) ∧
      (W ⊓ pieriTail ℂ n ((b z).val+1)) ⊓ flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ ≠ ⊥) ↔
    ∀ i : Fin p, i.val+1 ≤ Module.finrank ℂ ↥(W ⊓ pieriTail ℂ n (pieriHardFirstWord b z O.card hFit i).val) := by
  have hHead : b z = a z := Fin.ext (hFirst.2 z hzj).symm
  have ht := pieriTail_inf_omittedRows_eq_hardFirstTail a b ha z hz hHead O hO
  have hRank := pieri_initial_firstBranch_iff_hardShift (pieriTail ℂ n) (pieriTail_antitone ℂ n)
    (Fin.val ∘ b) z hz ((b z).val + O.card + 1) (by change (b z).val + 1 ≤ _; omega) W
    (flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ) ht
  have hWord (i : Fin p) : (pieriHardFirstWord b z O.card hFit i).val =
      if i = z then (b z).val + O.card + 1 else (b i).val := by
    by_cases hi : i = z
    · subst i; simp
    · simp [pieriHardFirstWord_of_ne b _ hFit hi, hi]
  refine hRank.trans ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · rw [hWord i]
    exact h i
  · have hi := h i
    rw [hWord i] at hi
    exact hi

/-- The hard first branch gives the ordinary middle-frame Schubert
bound after undoing the reversal of the tail coordinates. -/
theorem pieri_stage_firstBranch_iff_hardHeadFrameBounds
    (a b : Fin p → Fin n) (ha : StrictAnti a)
    (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b))
    (z j : Fin p) (hz : z.val = 0) (hzj : z < j)
    (hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b) j)
    (O : Finset (Fin n)) (hO : ∀ i : Fin n, i ∈ O ↔ a z < i ∧ i.val ≤ (a z).val + O.card)
    (hFit : (b z).val + O.card + 1 < n)
    (W : Submodule ℂ (Fin n → ℂ)) (F : Matrix (Fin n) (Fin n) ℂ) (hF : F.det ≠ 0) :
    let X := (W.map F.mulVecLin).map (pieriReverseRead n)
    ((∀ i : Fin p, i.val+1 ≤ Module.finrank ℂ
      ↥(X ⊓ pieriTail ℂ n (pieriIncrement (Fin.val ∘ b) z i))) ∧
      (X ⊓ pieriTail ℂ n ((b z).val+1)) ⊓ flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ ≠ ⊥) ↔
    ∀ k ≤ n, (pieriWordHeadPositions (pieriHardFirstWord b z O.card hFit) ∩ spectralPrefix n k).card ≤
      Module.finrank ℂ ↥(W ⊓ (coordinateHead n k).comap F.mulVecLin) := by
  let c := pieriHardFirstWord b z O.card hFit
  have hc : StrictAnti c := fun _ _ hik ↦ (pieriInterlacing_hardFirstWord a b z hz O.card hFit hInter).1.strictAnti hik
  exact (pieri_stage_firstBranch_iff_hardTailBounds a b ha z j hz hzj hFirst O hO hFit _).trans
    (pieriTailBounds_iff_headFrameBounds c hc W F hF)

end QtSelection.LR.Horn
