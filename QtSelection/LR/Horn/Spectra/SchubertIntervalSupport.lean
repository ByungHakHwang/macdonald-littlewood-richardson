import QtSelection.LR.Horn.Spectra.SchubertCoordinateSubspace

/-!
# Support of a plane incident to two opposite coordinate flags

The head and tail incidence conditions at a coordinate outside every
selected interval split the plane into subspaces on either side of that
coordinate. Consequently all its vectors vanish there.
-/

noncomputable section

namespace QtSelection.LR.Horn

private abbrev Vectors (n : ℕ) := Fin n → ℂ

variable {n p : ℕ}

/-- The union of the coordinate intervals between corresponding tail
and head positions. -/
def schubertIntervalSupport (a c : Fin p → Fin n) : Finset (Fin n) :=
  Finset.univ.biUnion fun i ↦ Finset.Icc (a i) (c i)

@[simp] theorem mem_schubertIntervalSupport (a c : Fin p → Fin n) (j : Fin n) :
    j ∈ schubertIntervalSupport a c ↔ ∃ i, a i ≤ j ∧ j ≤ c i := by
  simp [schubertIntervalSupport]

private theorem flagCoordinateSubspace_inf_Iio_Ioi (j : Fin n) :
    flagCoordinateSubspace (Finset.Iio j) ⊓ flagCoordinateSubspace (Finset.Ioi j) = ⊥ := by
  rw [flagCoordinateSubspace_inf]
  apply Submodule.finrank_eq_zero.mp
  rw [finrank_flagCoordinateSubspace]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact ((Finset.mem_Iio.mp (Finset.mem_inter.mp hi).1).not_ge (Finset.mem_Ioi.mp (Finset.mem_inter.mp hi).2).le)

/-- Opposite head and tail incidence bounds confine the common plane to
the coordinate span of the selected intervals. -/
theorem le_flagCoordinateSubspace_schubertIntervalSupport {a c : Fin p → Fin n}
    {W : Submodule ℂ (Vectors n)} (hW : Module.finrank ℂ W = p)
    (hTail : ∀ i, p - i.val ≤
      Module.finrank ℂ ↥(W ⊓ flagCoordinateSubspace (Finset.Ici (a i))))
    (hHead : ∀ i, i.val + 1 ≤
      Module.finrank ℂ ↥(W ⊓ flagCoordinateSubspace (Finset.Iic (c i)))) :
    W ≤ flagCoordinateSubspace (schubertIntervalSupport a c) := by
  classical
  intro x hx
  rw [mem_flagCoordinateSubspace]
  intro j hj
  let P (k : ℕ) : Prop := ∀ i : Fin p, i.val < k → a i ≤ j
  let s := Nat.findGreatest P p
  have hs : s ≤ p := Nat.findGreatest_le _
  have hP : P s := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim)
  let F := W ⊓ flagCoordinateSubspace (Finset.Iio j)
  let G := W ⊓ flagCoordinateSubspace (Finset.Ioi j)
  have hF : s ≤ Module.finrank ℂ F := by
    by_cases ht : 0 < s
    · let i : Fin p := ⟨s - 1, by omega⟩
      have hai : a i ≤ j := hP i (by dsimp [i]; omega)
      have hci : c i < j := lt_of_not_ge fun hci ↦ hj ((mem_schubertIntervalSupport a c j).mpr ⟨i, hai, hci⟩)
      have hSub : flagCoordinateSubspace (Finset.Iic (c i)) ≤ flagCoordinateSubspace (Finset.Iio j) :=
        flagCoordinateSubspace_mono fun k hk ↦ Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hk).trans_lt hci)
      have hRank := (hHead i).trans (Submodule.finrank_mono (inf_le_inf_left W hSub))
      exact (show s = i.val + 1 by dsimp [i]; omega) ▸ hRank
    · omega
  have hG : p - s ≤ Module.finrank ℂ G := by
    by_cases ht : s < p
    · let i : Fin p := ⟨s, ht⟩
      have hai : j < a i := by
        by_contra! hle
        have hPos : P (s + 1) := by
          intro k hk
          by_cases hks : k.val < s
          · exact hP k hks
          · have he : k = i := Fin.ext (by dsimp [i]; omega)
            exact he ▸ hle
        have hMax : s + 1 ≤ s := Nat.le_findGreatest (by omega) hPos
        omega
      have hSub : flagCoordinateSubspace (Finset.Ici (a i)) ≤ flagCoordinateSubspace (Finset.Ioi j) :=
        flagCoordinateSubspace_mono fun k hk ↦ Finset.mem_Ioi.mpr (hai.trans_le (Finset.mem_Ici.mp hk))
      exact (hTail i).trans (Submodule.finrank_mono (inf_le_inf_left W hSub))
    · omega
  have hInf : F ⊓ G = ⊥ := by
    apply le_antisymm _ bot_le
    rw [← flagCoordinateSubspace_inf_Iio_Ioi j]
    exact inf_le_inf inf_le_right inf_le_right
  have hRank := Submodule.finrank_sup_add_finrank_inf_eq F G
  rw [hInf, finrank_bot, Nat.add_zero] at hRank
  have hSup : F ⊔ G = W := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left)
    omega
  have hComplement : F ⊔ G ≤ flagCoordinateSubspace ({j}ᶜ) := by
    apply sup_le
    · exact inf_le_right.trans (flagCoordinateSubspace_mono fun k hk ↦ by
        simp [(Finset.mem_Iio.mp hk).ne])
    · exact inf_le_right.trans (flagCoordinateSubspace_mono fun k hk ↦ by
        simp [(Finset.mem_Ioi.mp hk).ne'])
  rw [hSup] at hComplement
  exact (mem_flagCoordinateSubspace _ _).mp (hComplement hx) j (by simp)

/-- The total interval capacity is the sum of the individual lengths. -/
theorem sum_card_schubertIntervals {a c : Fin p → Fin n} (hac : ∀ i, a i ≤ c i) :
    (∑ i, (Finset.Icc (a i) (c i)).card) = p + ∑ i, ((c i).val - (a i).val) := by
  have h (i : Fin p) : (Finset.Icc (a i) (c i)).card = 1 + ((c i).val - (a i).val) := by
    rw [Fin.card_Icc]
    have hi := hac i
    change (a i).val ≤ (c i).val at hi
    omega
  simp_rw [h, Finset.sum_add_distrib]
  simp

/-- A shared coordinate strictly lowers the capacity of the union. -/
theorem card_schubertIntervalSupport_lt_of_overlap {a c : Fin p → Fin n}
    {i j : Fin p} (hij : i ≠ j) (hOverlap : ((Finset.Icc (a i) (c i)) ∩ (Finset.Icc (a j) (c j))).Nonempty) :
    (schubertIntervalSupport a c).card < ∑ k, (Finset.Icc (a k) (c k)).card := by
  classical
  let B (k : Fin p) := Finset.Icc (a k) (c k)
  let U := (Finset.univ.erase i).biUnion B
  have hUnion : schubertIntervalSupport a c = B i ∪ U := by
    unfold schubertIntervalSupport
    change Finset.univ.biUnion B = _
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i)]
    exact Finset.biUnion_insert
  obtain ⟨x, hx⟩ := hOverlap
  have hPos : 0 < (B i ∩ U).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp hx).1, Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩,
      (Finset.mem_inter.mp hx).2⟩⟩⟩
  have h := Finset.card_union_add_card_inter (B i) U
  have hU : U.card ≤ ∑ k ∈ Finset.univ.erase i, (B k).card := Finset.card_biUnion_le
  have hSum := Finset.sum_erase_add (s := Finset.univ) (fun k ↦ (B k).card) (Finset.mem_univ i)
  rw [hUnion]
  change (B i ∪ U).card < ∑ k, (B k).card
  omega

end QtSelection.LR.Horn
