import QtSelection.LR.Horn.Spectra.SchubertFlagDuality

/-!
# Schubert positions and induced flags

The positions of a subspace in a complete flag are exactly its rank
jumps. Deleting the repeated intersection steps gives a complete flag
on the subspace. Taking positions in this induced flag composes the
two increasing index embeddings.
-/

noncomputable section

namespace QtSelection.LR.Horn

open scoped Classical

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- The indices where the rank of the intersection with the flag increases. -/
noncomputable def flagPosition (W : Submodule ℂ E) (F : ℕ → Submodule ℂ E) :
    Finset (Fin n) :=
  Finset.univ.filter fun i ↦ Module.finrank ℂ ↥(W ⊓ F i.val) <
    Module.finrank ℂ ↥(W ⊓ F (i.val + 1))

omit [FiniteDimensional ℂ E] in
@[simp] theorem mem_flagPosition (W : Submodule ℂ E) (F : ℕ → Submodule ℂ E)
    (i : Fin n) :
    i ∈ flagPosition W F ↔
      Module.finrank ℂ ↥(W ⊓ F i.val) < Module.finrank ℂ ↥(W ⊓ F (i.val + 1)) := by
  simp [flagPosition]

private theorem prefix_succ_eq_insert (a : Fin n) :
    spectralPrefix n (a.val + 1) = insert a (spectralPrefix n a.val) := by
  ext i
  rw [mem_spectralPrefix, Finset.mem_insert, mem_spectralPrefix, Nat.lt_succ_iff, le_iff_lt_or_eq,
      Fin.val_inj, or_comm]

private theorem finrank_inf_flag_succ_le (W : Submodule ℂ E) (F : ℕ → Submodule ℂ E)
    (hF : Monotone F) (hDim : ∀ a ≤ n, Module.finrank ℂ (F a) = a)
    {a : ℕ} (ha : a < n) :
    Module.finrank ℂ ↥(W ⊓ F (a + 1)) ≤ Module.finrank ℂ ↥(W ⊓ F a) + 1 := by
  have hFle : F a ≤ F (a + 1) := hF (Nat.le_succ a)
  have hI := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ F (a + 1)) (F a)
  rw [inf_assoc, inf_eq_right.mpr hFle, hDim _ ha.le] at hI
  have hSup := Submodule.finrank_mono (sup_le inf_le_right hFle :
    (W ⊓ F (a + 1)) ⊔ F a ≤ F (a + 1))
  rw [hDim _ (Nat.succ_le_of_lt ha)] at hSup
  omega

/-- The number of jumps before a flag step is its intersection dimension. -/
theorem finrank_inf_eq_card_flagPosition_prefix (W : Submodule ℂ E) (F : ℕ → Submodule ℂ E)
    (hF : Monotone F) (hDim : ∀ a ≤ n, Module.finrank ℂ (F a) = a)
    (a : ℕ) (ha : a ≤ n) :
    Module.finrank ℂ ↥(W ⊓ F a) = (flagPosition (n := n) W F ∩ spectralPrefix n a).card := by
  induction a with
  | zero =>
    have hF₀ : F 0 = ⊥ := Submodule.finrank_eq_zero.mp (hDim 0 (Nat.zero_le n))
    have hp : spectralPrefix n 0 = ∅ := by ext i; simp
    rw [hF₀, inf_bot_eq, finrank_bot, hp, Finset.inter_empty, Finset.card_empty]
  | succ a ih =>
    let i : Fin n := ⟨a, Nat.lt_of_succ_le ha⟩
    let I := flagPosition (n := n) W F
    have ih' := ih (Nat.le_of_succ_le ha)
    have hP : spectralPrefix n (a + 1) = insert i (spectralPrefix n a) := prefix_succ_eq_insert i
    have hiP : i ∉ spectralPrefix n a := by simp [i]
    change Module.finrank ℂ ↥(W ⊓ F (a+1)) = (I ∩ spectralPrefix n (a+1)).card
    rw [hP]
    by_cases hi : i ∈ I
    · have hSet : I ∩ insert i (spectralPrefix n a) = insert i (I ∩ spectralPrefix n a) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_inter]
        constructor
        · rintro ⟨hx, rfl | hp⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hp⟩
        · rintro (rfl | ⟨hx, hp⟩)
          · exact ⟨hi, Or.inl rfl⟩
          · exact ⟨hx, Or.inr hp⟩
      have hl := (mem_flagPosition W F i).mp hi
      have hu := finrank_inf_flag_succ_le W F hF hDim i.isLt
      change Module.finrank ℂ ↥(W ⊓ F a) < Module.finrank ℂ ↥(W ⊓ F (a+1)) at hl
      change Module.finrank ℂ ↥(W ⊓ F (a+1)) ≤ Module.finrank ℂ ↥(W ⊓ F a) + 1 at hu
      have he : Module.finrank ℂ ↥(W ⊓ F (a+1)) = Module.finrank ℂ ↥(W ⊓ F a) + 1 := by
        omega
      rw [hSet, Finset.card_insert_of_notMem (fun hx ↦ hiP (Finset.mem_inter.mp hx).2), he, ih']
    · have hSet : I ∩ insert i (spectralPrefix n a) = I ∩ spectralPrefix n a := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hx, rfl | hp⟩
          · exact (hi hx).elim
          · exact ⟨hx, hp⟩
        · rintro ⟨hx, hp⟩
          exact ⟨hx, Or.inr hp⟩
      have he : Module.finrank ℂ ↥(W ⊓ F (a+1)) = Module.finrank ℂ ↥(W ⊓ F a) :=
        Nat.le_antisymm (Nat.le_of_not_gt (fun hn ↦ hi ((mem_flagPosition W F i).mpr hn)))
          (Submodule.finrank_mono (inf_le_inf_left W (hF (Nat.le_succ a))))
      rw [hSet, he, ih']

/-- The number of selected positions is the dimension of the subspace. -/
theorem card_flagPosition (W : Submodule ℂ E) (F : ℕ → Submodule ℂ E)
    (hE : Module.finrank ℂ E = n) (hF : Monotone F)
    (hDim : ∀ a ≤ n, Module.finrank ℂ (F a) = a) :
    (flagPosition (n := n) W F).card = Module.finrank ℂ W := by
  have h := finrank_inf_eq_card_flagPosition_prefix W F hF hDim n le_rfl
  have hTop : F n = ⊤ := Submodule.eq_top_of_finrank_eq ((hDim n le_rfl).trans hE.symm)
  have hp : spectralPrefix n n = Finset.univ := by ext j; simp [j.isLt]
  rw [hTop, inf_top_eq, hp, Finset.inter_univ] at h
  exact h.symm

/-- The distinct intersections with the ambient flag form the induced
flag on a subspace. -/
def inducedFlag (W : Submodule ℂ E) (F : ℕ → Submodule ℂ E) (n a : ℕ) : Submodule ℂ W :=
  if ha : a = 0 then ⊥ else
    if h : a ≤ (flagPosition (n := n) W F).card then
      (F ((position (flagPosition (n := n) W F) ⟨a-1, by omega⟩).val + 1)).comap W.subtype
    else ⊤

omit [FiniteDimensional ℂ E] in
@[simp] theorem inducedFlag_zero (W : Submodule ℂ E) (F : ℕ → Submodule ℂ E) :
    inducedFlag W F n 0 = ⊥ := by simp [inducedFlag]

end QtSelection.LR.Horn
