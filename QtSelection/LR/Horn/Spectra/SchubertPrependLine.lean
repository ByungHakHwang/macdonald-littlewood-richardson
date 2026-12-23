import QtSelection.LR.Horn.Spectra.SchubertRowHeadIncidence

/-!
# Prepending a transverse line to a head flag

A row of the maximal width requires the plane to contain a line. Adding
this line as the first step of a transverse flag rotates its index set.
The last position is required in the original flag condition.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- The new position set obtained by prepending a line to a head flag. -/
def prependLinePositions (I : Finset (Fin (n+1))) : Finset (Fin (n+1)) :=
  I.map (finRotate (n+1)).toEmbedding

theorem card_prefix_prependLinePositions (I : Finset (Fin (n+1))) (hLast : Fin.last n ∈ I)
    {k : ℕ} (hk : k ≤ n) : ((prependLinePositions I) ∩ spectralPrefix (n+1) (k+1)).card =
      (I ∩ spectralPrefix (n+1) k).card + 1 := by
  classical
  let e := finRotate (n+1)
  have hMap : prependLinePositions I ∩ spectralPrefix (n+1) (k+1) =
      (insert (Fin.last n) (I ∩ spectralPrefix (n+1) k)).map e.toEmbedding := by
    ext x
    obtain ⟨j, rfl⟩ := e.surjective x
    rw [Finset.mem_inter, prependLinePositions, Finset.mem_map_equiv, Finset.mem_map_equiv, e.symm_apply_apply]
    change j ∈ I ∧ e j ∈ spectralPrefix (n+1) (k+1) ↔ _
    by_cases h : j = Fin.last n
    · subst j
      have h0 : e (Fin.last n) = 0 := finRotate_last
      simp [h0, mem_spectralPrefix, hLast]
    · have hJ : j.val < n := by
        have hj := j.isLt
        have hn : j.val ≠ n := fun he ↦ h (Fin.ext he)
        omega
      have hE : (e j).val = j.val+1 := congrArg Fin.val (finRotate_of_lt hJ)
      simp [h, mem_spectralPrefix, hE]
  have hNot : Fin.last n ∉ I ∩ spectralPrefix (n+1) k := by
    simp only [Finset.mem_inter, mem_spectralPrefix, Fin.val_last, not_and]
    exact fun _ ↦ not_lt_of_ge hk
  rw [hMap, Finset.card_map, Finset.card_insert_of_notMem hNot]

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

private theorem finrank_inf_prepend_line (L W H : Submodule ℂ E) (hLW : L ≤ W)
    (hDis : Disjoint L H) (hL : Module.finrank ℂ L = 1) :
    Module.finrank ℂ ↥(W ⊓ (L ⊔ H)) = Module.finrank ℂ ↥(W ⊓ H) + 1 := by
  rw [inf_comm W (L ⊔ H), sup_inf_assoc_of_le H hLW, inf_comm H W]
  have hL' : Disjoint L (W ⊓ H) := hDis.mono_right inf_le_right
  have h := Submodule.finrank_sup_add_finrank_inf_eq L (W ⊓ H)
  rw [hL'.eq_bot, finrank_bot, add_zero, hL] at h
  omega

/-- For a plane containing the prepended line, the original weak head
conditions are equivalent to the rotated conditions on the prepended flag. -/
theorem headFlagIncidence_prependLine_iff
    (I : Finset (Fin (n+1))) (hLast : Fin.last n ∈ I) (hI : I.card = p)
    (W L : Submodule ℂ E) (hW : Module.finrank ℂ W = p) (hL : Module.finrank ℂ L = 1)
    (F G : ℕ → Submodule ℂ E) (hF₀ : F 0 = ⊥) (hFtop : F (n+1) = ⊤)
    (hG : ∀ k ≤ n, G (k+1) = L ⊔ F k)
    (hDis : ∀ k ≤ n, Disjoint L (F k)) :
    (∀ k ≤ n+1, (prependLinePositions I ∩ spectralPrefix (n+1) k).card ≤ Module.finrank ℂ ↥(W ⊓ G k)) ↔
    L ≤ W ∧ ∀ k ≤ n+1, (I ∩ spectralPrefix (n+1) k).card ≤ Module.finrank ℂ ↥(W ⊓ F k) := by
  constructor
  · intro h
    have hOne := h 1 (by omega)
    rw [card_prefix_prependLinePositions I hLast (Nat.zero_le n), hG 0 (Nat.zero_le n), hF₀, sup_bot_eq] at hOne
    have hLW : L ≤ W := by
      have hEq : W ⊓ L = L := Submodule.eq_of_le_of_finrank_le inf_le_right (by
        rw [hL]; omega)
      exact inf_eq_right.mp hEq
    refine ⟨hLW, fun k hk ↦ ?_⟩
    by_cases hkn : k ≤ n
    · have h' := h (k+1) (by omega)
      rw [card_prefix_prependLinePositions I hLast hkn, hG k hkn,
        finrank_inf_prepend_line L W (F k) hLW (hDis k hkn) hL] at h'
      omega
    · have he : k = n+1 := by omega
      rw [he, hFtop, inf_top_eq, hW]
      exact (Finset.card_le_card Finset.inter_subset_left).trans_eq hI
  · rintro ⟨hLW, h⟩ k hk
    cases k with
    | zero =>
      have hEmpty : spectralPrefix (n+1) 0 = ∅ := by ext i; simp [mem_spectralPrefix]
      simp [hEmpty]
    | succ k =>
      have hkn : k ≤ n := by omega
      rw [card_prefix_prependLinePositions I hLast hkn, hG k hkn,
        finrank_inf_prepend_line L W (F k) hLW (hDis k hkn) hL]
      exact Nat.add_le_add_right (h k (by omega)) 1

/-- A transverse line cannot belong to a plane satisfying a head flag
condition whose largest pivot is smaller than the last slot. -/
theorem last_mem_of_headFlagIncidence_of_transverse_line
    (I : Finset (Fin (n+1))) (hI : I.card = p) (W L H : Submodule ℂ E)
    (hW : Module.finrank ℂ W = p) (hL : Module.finrank ℂ L = 1) (hLW : L ≤ W)
    (hDis : Disjoint L H)
    (h : (I ∩ spectralPrefix (n+1) n).card ≤ Module.finrank ℂ ↥(W ⊓ H)) : Fin.last n ∈ I := by
  by_contra hn
  have hPrefix : I ∩ spectralPrefix (n+1) n = I := by
    apply Finset.inter_eq_left.mpr
    intro i hi
    apply (mem_spectralPrefix i).mpr
    have hNot : i.val ≠ n := fun he ↦ by
      have hiLast : i = Fin.last n := Fin.ext (by simpa only [Fin.val_last] using he)
      exact hn (hiLast ▸ hi)
    exact lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hNot
  rw [hPrefix, hI, ← hW] at h
  have hEq : W ⊓ H = W := Submodule.eq_of_le_of_finrank_le inf_le_left h
  have hLH : L ≤ H := hLW.trans (inf_eq_left.mp hEq)
  have hBot : L = ⊥ := le_antisymm ((le_inf le_rfl hLH).trans hDis.le_bot) bot_le
  have hZero := Submodule.finrank_eq_zero.mpr hBot
  rw [hL] at hZero
  exact Nat.one_ne_zero hZero

end QtSelection.LR.Horn
