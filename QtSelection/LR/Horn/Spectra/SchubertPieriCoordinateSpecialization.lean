import QtSelection.LR.Horn.Spectra.SchubertPieriCoordinateFrame
import QtSelection.LR.Horn.Spectra.SchubertPieriCoordinateTerminal

/-!
# The normalized terminal specialization in coordinate position

The moving relative section inside the coordinate complement of the
original word has the expected affine specialization. At that
specialization its incidence bounds are exactly those of the admissible
successor words.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n r : ℕ}

/-- The affine pencil section in a coordinate-supported subspace,
viewed inside the original ambient space. -/
def coordinatePieriSection (S : Finset (Fin n)) (i l : ℕ) (t : ℂ) :
    Submodule ℂ (Fin n → ℂ) :=
  ((pieriPencilSection ℂ S.card i l t 1).comap (pieriCoordinateFrame S).toLinearMap).map
    (flagCoordinateSubspace S).subtype

/-- Away from zero the relative section is the unnormalized
intersection with the moving special subspace in the ambient tail. -/
theorem coordinatePieriSection_eq_inf_of_ne_zero (S : Finset (Fin n)) (a l : ℕ)
    {t : ℂ} (ht : t ≠ 0) :
    coordinatePieriSection S (pieriCoordinateCut S a) l t =
      pieriTail ℂ n a ⊓ coordinatePieriSection S 0 l t := by
  unfold coordinatePieriSection
  rw [pieriPencilSection_eq_inf_of_ne_zero ℂ _ l 1 ht, Submodule.comap_inf,
    ← comap_pieriTail_eq_restricted_coordinate_cut, inf_comm ((pieriTail ℂ n a).comap _),
    ← Submodule.map_inf_eq_map_inf_comap, inf_comm]

/-- At zero the normalized relative section at a surviving position
is the supported ambient tail after that position. -/
theorem coordinatePieriSection_zero_of_mem (S : Finset (Fin n)) {a : Fin n}
    (ha : a ∈ S) {l : ℕ} (hi : pieriCoordinateCut S a.val < l) (hl : l ≤ S.card) :
    coordinatePieriSection S (pieriCoordinateCut S a.val) l 0 =
      flagCoordinateSubspace S ⊓ pieriTail ℂ n (a.val+1) := by
  unfold coordinatePieriSection
  rw [pieriPencilSection_zero_one ℂ hi hl, ← pieriCoordinateCut_succ_of_mem S ha,
    ← comap_pieriTail_eq_restricted_coordinate_cut, Submodule.map_comap_subtype]

/-- The normalized coordinate family of a truncated first change
specializes to the union over its admissible Pieri successors. -/
theorem pieri_coordinatePencil_terminal_specialization {j : Fin r} (hj : j.val+1 = r)
    (a b : Fin r → Fin n) (ha : StrictAnti a)
    (hInter : PieriInterlacing (fun i ↦ (a i).val) (fun i ↦ (b i).val))
    (hBefore : ∀ i < j, b i = a i) (hShift : (a j).val < (b j).val)
    {l : ℕ} (hi : pieriCoordinateCut (Finset.univ.image a)ᶜ (b j).val < l)
    (hl : l ≤ (Finset.univ.image a)ᶜ.card) (W : Submodule ℂ (Fin n → ℂ)) :
    let S := (Finset.univ.image a)ᶜ
    let U := coordinatePieriSection S (pieriCoordinateCut S (b j).val) l 0
    let F := pieriTail ℂ n
    ((∀ i : Fin r, i.val+1 ≤ Module.finrank ℂ ↥(W ⊓ F (b i).val)) ∧ W ⊓ U ≠ ⊥) ↔
      ∃ k : Fin r, PieriInterlacing (fun i ↦ (a i).val) (pieriIncrement (fun i ↦ (b i).val) k) ∧
        FirstPieriChange (fun i ↦ (a i).val) (pieriIncrement (fun i ↦ (b i).val) k) k ∧
        ∀ i : Fin r, i.val+1 ≤ Module.finrank ℂ
          ↥(W ⊓ F (pieriIncrement (fun i ↦ (b i).val) k i)) := by
  dsimp only
  have hIn : b j ∈ (Finset.univ.image a)ᶜ := by
    apply Finset.mem_compl.mpr
    intro hMem
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hMem
    by_cases he : k = j
    · subst k
      exact hShift.ne (congrArg Fin.val hk)
    · have hklt : k < j := show k.val < j.val from by
        have hne : k.val ≠ j.val := fun h ↦ he (Fin.ext h)
        have := k.isLt
        omega
      exact (hInter.2 k j hklt).ne (congrArg Fin.val hk).symm
  rw [coordinatePieriSection_zero_of_mem _ hIn hi hl]
  have hSupport := pieri_coordinate_terminal_incidence_iff hj a b ha hInter hBefore W
  dsimp only at hSupport
  rw [hSupport]
  have hFirst : FirstPieriChange (fun i ↦ (a i).val) (fun i ↦ (b i).val) j :=
    ⟨hShift, fun i hi ↦ congrArg Fin.val (hBefore i hi).symm⟩
  constructor
  · rintro ⟨k, hGap, hRank⟩
    have hk : k ≤ j := show k.val ≤ j.val from by have := k.isLt; omega
    obtain ⟨hStrip, hStep⟩ := pieriInterlacing_increment_of_gap_before_first hInter hFirst hk hGap
    exact ⟨k, hStrip, hStep, hRank⟩
  · rintro ⟨k, hStrip, _, hRank⟩
    refine ⟨k, fun i hi ↦ ?_, hRank⟩
    have hGap := ((pieriInterlacing_increment_iff hInter k).mp hStrip) i hi
    exact hGap.trans_le (hInter.1 i)

end QtSelection.LR.Horn
