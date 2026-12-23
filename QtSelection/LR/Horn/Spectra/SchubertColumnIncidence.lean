import QtSelection.LR.Horn.Spectra.SchubertDimension
import QtSelection.LR.Horn.Spectra.SchubertFlagDuality
import QtSelection.LR.Horn.Spectra.SchubertPieriCoefficients

/-!
# The special column Schubert incidence

The Schubert condition for a column reduces to one intersection dimension
with a complete flag. This is the flag condition corresponding to an
elementary symmetric Schur factor.
-/

namespace QtSelection.LR.Horn

open YoungDiagram

private theorem position_add_rowLen_tau {n : ℕ} (S : Finset (Fin n)) (i : Fin S.card) :
    (position S i).val + (tau S).rowLen i.val = n - S.card + i.val := by
  have hrow := rowLen_pi S i.rev
  rw [Fin.rev_rev] at hrow
  have hpos := card_compl_filter_lt_position_add S i
  have hwidth := (rowLen_anti (pi S) 0 i.rev.val (Nat.zero_le _)).trans (pi_rowLen_zero_le S)
  rw [tau_eq_rectangularComplement_pi, rowLen_rectangularComplement]
  have hcard : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  rw [hcard]
  omega

private theorem columnHeight_le_of_tau_eq {n d : ℕ} (S : Finset (Fin n))
    (hS : tau S = (rowShape d).transpose) : d ≤ S.card := by
  by_contra! hd
  have h : S.card < (tau S).colLen 0 := by
    rw [hS, colLen_transpose, rowShape_rowLen, ite_eq_left rfl]
    exact hd
  obtain ⟨hi, _, _⟩ := (mem_tau S).mp (mem_iff_lt_colLen.mpr h)
  exact (Nat.lt_irrefl _ hi).elim

/-- For a column of size `d`, the full Schubert incidence amounts to
intersecting the flag step of dimension `n - r + d - 1` in dimension at least
`d`, where `r` is the dimension of the plane. The empty column gives the
automatic incidence. -/
theorem flagIncidence_iff_column {n d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (W : Submodule ℂ E) (F : ℕ → Submodule ℂ E)
    (hE : Module.finrank ℂ E = n) (hF : Monotone F)
    (hDim : ∀ a ≤ n, Module.finrank ℂ (F a) = a)
    (S : Finset (Fin n)) (hW : Module.finrank ℂ W = S.card)
    (hS : tau S = (rowShape d).transpose) :
    FlagIncidence W F S ↔ d ≤ Module.finrank ℂ ↥(W ⊓ F (n - S.card + d - 1)) := by
  let a := n - S.card + d - 1
  have hd := columnHeight_le_of_tau_eq S hS
  have hSn : S.card ≤ n := by simpa using S.card_le_univ
  have ha : a ≤ n := by dsimp [a]; omega
  have hstep (i : Fin S.card) :
      (position S i).val + 1 = n - S.card + i.val + if i.val < d then 0 else 1 := by
    have h := position_add_rowLen_tau S i
    rw [hS, rowLen_transpose, rowShape_colLen] at h
    split_ifs at h ⊢ <;> omega
  rw [flagIncidence_iff_position W F hF S]
  constructor
  · intro h
    by_cases h0 : 0 < d
    · let i : Fin S.card := ⟨d - 1, by omega⟩
      have hi : i.val < d := by dsimp [i]; omega
      have hStep := hstep i
      rw [ite_eq_left hi, Nat.add_zero] at hStep
      have he : (position S i).val + 1 = a := by dsimp [a, i] at hStep ⊢; omega
      have hBound := h i
      rw [he, show i.val + 1 = d by dsimp [i]; omega] at hBound
      exact hBound
    · exact (Nat.eq_zero_of_not_pos h0).symm ▸ Nat.zero_le _
  · intro h i
    let b := (position S i).val + 1
    have hb : b ≤ n := Nat.succ_le_of_lt (position S i).isLt
    have hStep := hstep i
    change b = _ at hStep
    by_cases hi : i.val < d
    · rw [ite_eq_left hi, Nat.add_zero] at hStep
      have hba : b ≤ a := by dsimp [a]; omega
      have hFba := hF hba
      have hr := finrank_inf_add_ge_of_le (inf_le_right : W ⊓ F a ≤ F a) hFba
      rw [inf_assoc, inf_eq_right.mpr hFba, hDim a ha, hDim b hb] at hr
      change i.val + 1 ≤ Module.finrank ℂ ↥(W ⊓ F b)
      change d ≤ Module.finrank ℂ ↥(W ⊓ F a) at h
      dsimp [a] at h hr
      omega
    · rw [ite_eq_right hi] at hStep
      have hr := finrank_inf_add_ge_of_le (S := W) (T := F b) (U := ⊤) le_top le_top
      rw [finrank_top, hE, hW, hDim b hb] at hr
      change i.val + 1 ≤ Module.finrank ℂ ↥(W ⊓ F b)
      omega

end QtSelection.LR.Horn
