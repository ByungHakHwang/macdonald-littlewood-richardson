import QtSelection.LR.Horn.Spectra.SchubertPieriTerminalBranches
import QtSelection.LR.Horn.Spectra.SchubertPieriPencil
import QtSelection.LR.Horn.Spectra.SchubertCoordinateSubspace

/-!
# The terminal Pieri branch in adapted coordinate position

At the terminal stage the subspace in the restricted flag is supported
on the complement of the original positions. Counting its remaining
coordinates supplies the critical dimensions and terminal incidence
bounds for the shifted-branch decomposition.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n r : ℕ}

private def tailSlots (n a : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ a ≤ i.val

private theorem mem_tailSlots (a : ℕ) (i : Fin n) : i ∈ tailSlots n a ↔ a ≤ i.val := by
  simp [tailSlots]

private theorem card_tailSlots (n a : ℕ) : (tailSlots n a).card = n-a := by
  by_cases ha : a < n
  · have hSet : tailSlots n a = Finset.Ici (⟨a, ha⟩ : Fin n) := by
      ext i
      rw [mem_tailSlots]
      exact (Finset.mem_Ici : i ∈ Finset.Ici (⟨a, ha⟩ : Fin n) ↔ (⟨a, ha⟩ : Fin n) ≤ i).symm
    rw [hSet, Fin.card_Ici]
  · have hSet : tailSlots n a = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact ha (((mem_tailSlots a i).mp hi).trans_lt i.isLt)
    rw [hSet, Finset.card_empty, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt ha)]

private theorem pieriTail_eq_flagCoordinate (n a : ℕ) :
    pieriTail ℂ n a = flagCoordinateSubspace (tailSlots n a) := by
  ext x
  rw [mem_pieriTail, mem_flagCoordinateSubspace]
  simp only [mem_tailSlots, not_le]

private theorem finrank_pieriTail_all (n a : ℕ) : Module.finrank ℂ (pieriTail ℂ n a) = n-a := by
  rw [pieriTail_eq_flagCoordinate, finrank_flagCoordinateSubspace, card_tailSlots]

/-- Removing the selected pivots subtracts exactly the number of those
pivots inside the chosen coordinate tail. -/
theorem finrank_pieriTail_inf_coordinate_complement_add_card (S : Finset (Fin n)) (a : ℕ) :
    Module.finrank ℂ ↥(pieriTail ℂ n a ⊓ flagCoordinateSubspace Sᶜ) +
      (S ∩ tailSlots n a).card = n-a := by
  rw [pieriTail_eq_flagCoordinate, flagCoordinateSubspace_inf, finrank_flagCoordinateSubspace]
  have hUnion : (tailSlots n a ∩ Sᶜ) ∪ (S ∩ tailSlots n a) = tailSlots n a := by
    ext i
    by_cases hi : i ∈ S <;> simp [hi]
  have hDisjoint : Disjoint (tailSlots n a ∩ Sᶜ) (S ∩ tailSlots n a) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp hi).2) (Finset.mem_inter.mp hj).1
  rw [← Finset.card_union_of_disjoint hDisjoint, hUnion, card_tailSlots]

/-- An omitted coordinate row can be passed without changing the
supported part of a tail. -/
theorem pieriTail_inf_coordinateComplement_succ_of_mem (S : Finset (Fin n)) {i : Fin n}
    (hi : i ∈ S) :
    pieriTail ℂ n i.val ⊓ flagCoordinateSubspace Sᶜ =
      pieriTail ℂ n (i.val+1) ⊓ flagCoordinateSubspace Sᶜ := by
  apply le_antisymm ?_ (inf_le_inf_right _ (pieriTail_antitone ℂ n (Nat.le_succ _)))
  intro x hx
  refine ⟨(mem_pieriTail ℂ).mpr fun j hj ↦ ?_, hx.2⟩
  by_cases hji : j.val < i.val
  · exact (mem_pieriTail ℂ).mp hx.1 j hji
  · have hEq : j = i := Fin.ext (by omega)
    subst j
    exact (mem_flagCoordinateSubspace _ _).mp hx.2 i (fun hmem ↦ Finset.mem_compl.mp hmem hi)

/-- If the truncated word is interlaced with the original word, the
original pivots left above each shifted step are precisely the preceding
indices of the word. -/
theorem card_original_pivots_in_shifted_tail (a b : Fin r → Fin n)
    (ha : StrictAnti a) (h : PieriInterlacing (fun i ↦ (a i).val) (fun i ↦ (b i).val))
    (i : Fin r) :
    ((Finset.univ.image a) ∩ tailSlots n ((b i).val+1)).card = i.val := by
  classical
  let I := Finset.Iio i
  have hSet : (Finset.univ.image a) ∩ tailSlots n ((b i).val+1) = I.image a := by
    ext x
    constructor
    · rintro hx
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx₁
      refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
      apply Finset.mem_Iio.mpr
      by_contra! hji
      have hBound : (a j).val ≤ (b i).val := (show a j ≤ a i from ha.antitone hji).trans (h.1 i)
      exact (Nat.not_succ_le_self _) (((mem_tailSlots _ _).mp hx₂).trans hBound)
    · rintro hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
      exact (mem_tailSlots _ _).mpr (Nat.succ_le_of_lt (h.2 _ _ (Finset.mem_Iio.mp hj)))
  rw [hSet, Finset.card_image_of_injective _ ha.injective, Fin.card_Iio]

/-- A coordinate terminal step with the first shift at its last position
has exactly the support given by all admissible increments of that
truncated word. -/
theorem pieri_coordinate_terminal_incidence_iff {j : Fin r} (hj : j.val+1 = r)
    (a b : Fin r → Fin n) (ha : StrictAnti a)
    (hInter : PieriInterlacing (fun i ↦ (a i).val) (fun i ↦ (b i).val))
    (hBefore : ∀ i < j, b i = a i) (W : Submodule ℂ (Fin n → ℂ)) :
    let F := pieriTail ℂ n
    let L := flagCoordinateSubspace (Finset.univ.image a)ᶜ ⊓ F ((b j).val+1)
    ((∀ i : Fin r, i.val+1 ≤ Module.finrank ℂ ↥(W ⊓ F (b i).val)) ∧ W ⊓ L ≠ ⊥) ↔
      ∃ k : Fin r, (∀ i < k, (b k).val+1 < (b i).val) ∧
        ∀ i : Fin r, i.val+1 ≤ Module.finrank ℂ
          ↥(W ⊓ F (pieriIncrement (fun i ↦ (b i).val) k i)) := by
  dsimp only
  let F := pieriTail ℂ n
  let S := Finset.univ.image a
  let M := flagCoordinateSubspace Sᶜ
  let L := M ⊓ F ((b j).val+1)
  let β (i : Fin r) := (b i).val
  have hF : Antitone F := pieriTail_antitone ℂ n
  have hb : StrictAnti β := hInter.strictAnti
  have hr : 0 < r := Nat.zero_lt_of_lt j.isLt
  have hFdim (m : ℕ) (hm : m ≤ n) : Module.finrank ℂ (F m) + m = n := by
    rw [finrank_pieriTail_all]
    exact Nat.sub_add_cancel hm
  have hCut (i : Fin r) : F (β i+1) ⊓ L = F (β i+1) ⊓ M := by
    have hIJ : i ≤ j := show i.val ≤ j.val from by have := i.isLt; omega
    have hTail : F (β i+1) ≤ F (β j+1) := hF (Nat.add_le_add_right (hb.antitone hIJ) 1)
    exact le_antisymm (inf_le_inf_left _ inf_le_left)
      (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hTail)))
  have hContain (i : Fin r) : F (β i) ⊓ L ≤ F (β i+1) := by
    by_cases hi : i = j
    · subst i
      exact inf_le_right.trans inf_le_right
    · have hiLt : i < j := show i.val < j.val from by
        have hne : i.val ≠ j.val := fun he ↦ hi (Fin.ext he)
        have := i.isLt
        omega
      have hm : b i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (hBefore i hiLt).symm⟩
      calc
        _ ≤ F (β i) ⊓ M := inf_le_inf_left _ inf_le_left
        _ = F (β i+1) ⊓ M := pieriTail_inf_coordinateComplement_succ_of_mem S hm
        _ ≤ _ := inf_le_left
  have hShifted (i : Fin r) :
      Module.finrank ℂ ↥(F (β i+1) ⊓ L) + i.val = n-(β i+1) := by
    rw [hCut]
    have h := finrank_pieriTail_inf_coordinate_complement_add_card S (β i+1)
    rw [card_original_pivots_in_shifted_tail a b ha hInter i] at h
    exact h
  have hAt (i : Fin r) :
      Module.finrank ℂ ↥(F (β i) ⊓ L) + i.val + 1 = Module.finrank ℂ (F (β i)) := by
    have hEq : F (β i) ⊓ L = F (β i+1) ⊓ L :=
      le_antisymm (le_inf (hContain i) inf_le_right) (inf_le_inf_right _ (hF (Nat.le_succ _)))
    rw [hEq, finrank_pieriTail_all]
    have hs := hShifted i
    have hi := (b i).isLt
    change β i < n at hi
    omega
  have hCrit (i : Fin r) (hi : 0 < i.val) :
      Module.finrank ℂ ↥(F (β i) ⊓ L) + Module.finrank ℂ (pieriChosenFlag F β i.val) + 1 =
        Module.finrank ℂ ↥(pieriChosenFlag F β i.val ⊓ L) + Module.finrank ℂ (F (β i)) := by
    let k : Fin r := ⟨i.val-1, (Nat.sub_le _ _).trans_lt i.isLt⟩
    have hk : k.val+1 = i.val := Nat.sub_add_cancel hi
    have hPrev : pieriChosenFlag F β i.val = F (β k) :=
      (congrArg (pieriChosenFlag F β) hk.symm).trans (pieriChosenFlag_at F β k)
    rw [hPrev]
    have hLeft := hAt i
    have hRight := hAt k
    omega
  have hTerm (i : Fin r) : Module.finrank ℂ (F (β i+1)) <
      (i.val+1) + Module.finrank ℂ ↥(F (β i+1) ⊓ L) := by
    rw [finrank_pieriTail_all]
    have h := hShifted i
    omega
  have hLast : pieriChosenFlag F β r = F (β j) :=
    (congrArg (pieriChosenFlag F β) hj.symm).trans (pieriChosenFlag_at F β j)
  have hLastInf : W ⊓ L = (W ⊓ pieriChosenFlag F β r) ⊓ L := by
    rw [hLast, inf_assoc, inf_eq_right.mpr (inf_le_right.trans (hF (Nat.le_succ _)))]
  change _ ∧ W ⊓ L ≠ ⊥ ↔ _
  rw [hLastInf]
  exact pieri_terminal_incidence_iff_exists_increment hr F hF hFdim β hb
    (fun i ↦ (b i).isLt.le) L W hContain hCrit hTerm

end QtSelection.LR.Horn
