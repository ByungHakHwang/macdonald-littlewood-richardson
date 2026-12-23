import QtSelection.LR.Horn.Spectra.SchubertTwoFlags

/-!
# Orthogonal duality of flag incidences

The intersection dimension bounds along a complete flag can be written
as prefix counts of the selected positions. Orthogonal complementation
preserves the bounds with the flag reversed and the selected positions
replaced by the reversed complement.
-/

noncomputable section

open scoped InnerProductSpace

namespace QtSelection.LR.Horn

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- The incidence bounds for an increasing flag, expressed at each step
of the full flag. -/
def FlagIncidence (W : Submodule ℂ E) (F : ℕ → Submodule ℂ E)
    (S : Finset (Fin n)) : Prop :=
  ∀ a ≤ n, (S ∩ spectralPrefix n a).card ≤ Module.finrank ℂ ↥(W ⊓ F a)

private theorem card_inter_prefix_position (S : Finset (Fin n)) (i : Fin S.card) :
    (S ∩ spectralPrefix n ((position S i).val + 1)).card = i.val + 1 := by
  let p := position S i
  have hp : p ∈ S := position_mem S i
  have hSet : S ∩ spectralPrefix n (p.val + 1) = insert p (S.filter (fun x ↦ x < p)) := by
    ext x
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_filter, mem_spectralPrefix]
    have he : x.val < p.val + 1 ↔ x ≤ p := Nat.lt_succ_iff
    rw [he, le_iff_lt_or_eq]
    constructor
    · rintro ⟨hx, hlt | heq⟩
      · exact Or.inr ⟨hx, hlt⟩
      · exact Or.inl heq
    · rintro (rfl | ⟨hx, hlt⟩)
      · exact ⟨hp, Or.inr rfl⟩
      · exact ⟨hx, Or.inl hlt⟩
  rw [show (position S i).val = p.val from rfl, hSet,
    Finset.card_insert_of_notMem (by simp), card_filter_lt_position]

/-- For an increasing flag it suffices to impose the dimension bounds
at the enumerated chosen indices. -/
theorem flagIncidence_iff_position (W : Submodule ℂ E) (F : ℕ → Submodule ℂ E)
    (hF : Monotone F) (S : Finset (Fin n)) :
    FlagIncidence W F S ↔ ∀ i : Fin S.card,
      i.val + 1 ≤ Module.finrank ℂ ↥(W ⊓ F ((position S i).val + 1)) := by
  constructor
  · intro h i
    have hBound := h ((position S i).val + 1) (Nat.succ_le_of_lt (position S i).isLt)
    rwa [card_inter_prefix_position] at hBound
  · intro h a _
    let c := (S ∩ spectralPrefix n a).card
    by_cases hc : 0 < c
    · have hcs : c ≤ S.card := Finset.card_le_card Finset.inter_subset_left
      let i : Fin S.card := ⟨c - 1, by omega⟩
      have hi : (position S i).val < a := by
        by_contra! hle
        have hsub : S ∩ spectralPrefix n a ⊆ S.filter (fun x ↦ x < position S i) := by
          intro x hx
          obtain ⟨hxS, hxa⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_filter.mpr ⟨hxS, ((mem_spectralPrefix x).mp hxa).trans_le hle⟩
        have hCard := Finset.card_le_card hsub
        rw [card_filter_lt_position] at hCard
        change c ≤ c - 1 at hCard
        omega
      have he : c = i.val + 1 := by change _ = c - 1 + 1; omega
      change c ≤ _
      rw [he]
      exact (h i).trans (Submodule.finrank_mono (inf_le_inf_left W (hF (Nat.succ_le_of_lt hi))))
    · change c ≤ _
      omega

/-- Complement a set of positions and read it in reverse order. -/
def reflectedComplement (S : Finset (Fin n)) : Finset (Fin n) :=
  Sᶜ.map Fin.revPerm.toEmbedding

@[simp] theorem card_reflectedComplement (S : Finset (Fin n)) :
    (reflectedComplement S).card = n - S.card := by
  rw [reflectedComplement, Finset.card_map, Finset.card_compl, Fintype.card_fin]

private theorem map_compl_prefix_rev (a : ℕ) (ha : a ≤ n) :
    (spectralPrefix n (n - a))ᶜ.map Fin.revPerm.toEmbedding = spectralPrefix n a := by
  ext j
  rw [Finset.mem_map, mem_spectralPrefix]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hni := Nat.le_of_not_gt (fun h ↦ Finset.mem_compl.mp hi ((mem_spectralPrefix i).mpr h))
    change n - a ≤ i.val at hni
    change i.rev.val < a
    rw [Fin.val_rev]
    have hi' := i.isLt
    omega
  · intro hj
    refine ⟨j.rev, Finset.mem_compl.mpr ?_, Fin.rev_rev j⟩
    rw [mem_spectralPrefix, Fin.val_rev]
    have hj' := j.isLt
    omega

/-- The prefix counts of the original set and its reflected complement
differ by the index shift given by the ambient trace. -/
theorem card_inter_prefix_reflectedComplement (S : Finset (Fin n)) {a : ℕ} (ha : a ≤ n) :
    (reflectedComplement S ∩ spectralPrefix n a).card + S.card =
      a + (S ∩ spectralPrefix n (n - a)).card := by
  let P := spectralPrefix n (n - a)
  have hMap : Pᶜ.map Fin.revPerm.toEmbedding = spectralPrefix n a := map_compl_prefix_rev a ha
  have hS : (S ∩ Pᶜ).card + (S ∩ P).card = S.card := by
    have he : S \ P = S ∩ Pᶜ := by ext i; simp
    simpa only [he] using Finset.card_sdiff_add_card_inter S P
  have hP : (Sᶜ ∩ Pᶜ).card + (S ∩ Pᶜ).card = a := by
    have he : Pᶜ \ S = Sᶜ ∩ Pᶜ := by ext i; simp [and_comm]
    have hCard : Pᶜ.card = a := by
      rw [← Finset.card_map Fin.revPerm.toEmbedding, hMap, card_spectralPrefix ha]
    simpa only [he, hCard, Finset.inter_comm Pᶜ S] using Finset.card_sdiff_add_card_inter Pᶜ S
  rw [← hMap, reflectedComplement, ← Finset.map_inter, Finset.card_map]
  change (Sᶜ ∩ Pᶜ).card + S.card = a + (S ∩ P).card
  omega

private theorem finrank_inf_orthogonal_add (W F : Submodule ℂ E) :
    Module.finrank ℂ ↥(Wᗮ ⊓ Fᗮ) + (Module.finrank ℂ W + Module.finrank ℂ F) =
      Module.finrank ℂ E + Module.finrank ℂ ↥(W ⊓ F) := by
  rw [Submodule.inf_orthogonal]
  have hInf := Submodule.finrank_sup_add_finrank_inf_eq W F
  have hOrth := (W ⊔ F).finrank_add_finrank_orthogonal
  omega

/-- Orthogonal complement changes a flag-incidence problem into the
dual flag-incidence problem with the reflected complementary index set. -/
theorem flagIncidence_orthogonal_iff (W : Submodule ℂ E) (F : ℕ → Submodule ℂ E)
    (S : Finset (Fin n)) (hE : Module.finrank ℂ E = n) (hW : Module.finrank ℂ W = S.card)
    (hF : ∀ a ≤ n, Module.finrank ℂ (F a) = a) :
    FlagIncidence Wᗮ (fun a ↦ (F (n - a))ᗮ) (reflectedComplement S) ↔
      FlagIncidence W F S := by
  have hPoint (a : ℕ) (ha : a ≤ n) :
      (reflectedComplement S ∩ spectralPrefix n a).card ≤ Module.finrank ℂ ↥(Wᗮ ⊓ (F (n - a))ᗮ) ↔
        (S ∩ spectralPrefix n (n - a)).card ≤ Module.finrank ℂ ↥(W ⊓ F (n - a)) := by
    have hCount := card_inter_prefix_reflectedComplement S ha
    have hDim := finrank_inf_orthogonal_add W (F (n - a))
    rw [hE, hW, hF _ (Nat.sub_le _ _)] at hDim
    omega
  constructor
  · intro h a ha
    have h' := (hPoint (n - a) (Nat.sub_le _ _)).mp (h (n - a) (Nat.sub_le _ _))
    rwa [Nat.sub_sub_self ha] at h'
  · intro h a ha
    exact (hPoint a ha).mpr (h (n - a) (Nat.sub_le _ _))

end QtSelection.LR.Horn
