import QtSelection.LR.Horn.Spectra.FlagPluckerSemiInvariant

/-!
# Diagonal flag characters from consecutive gaps

The upper triangular character of a repeated-prefix tensor has
exponents given by the sorted weights, after subtracting their final
entries. Full determinants reinsert any omitted common level.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n : ℕ}

/-- The nonnegative adjacent differences of a decreasing integral list. -/
def flagGapCount (a : Fin (n+1) → ℕ) (k : Fin n) : ℕ := a k.castSucc - a k.succ

/-- Summing all adjacent gaps from a position recovers its distance
from the last weight. -/
theorem sum_flagGapCount_suffix (a : Fin (n+1) → ℕ) (ha : Antitone a) (j : Fin (n+1)) :
    (∑ k : Fin n, if j.val ≤ k.val then flagGapCount a k else 0) = a j - a (Fin.last n) := by
  induction n with
  | zero =>
    have hj : j = Fin.last 0 := by
      apply Fin.ext
      have h := j.isLt
      change j.val = 0
      omega
    subst j
    simp
  | succ n ih =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [Nat.sub_self]
      apply Finset.sum_eq_zero
      intro k _
      exact ite_eq_right (show ¬ (Fin.last (n+1)).val ≤ k.val from not_le_of_gt k.isLt)
    · rw [Fin.sum_univ_castSucc]
      let b : Fin (n+1) → ℕ := a ∘ Fin.castSucc
      have hb : Antitone b := ha.comp_monotone Fin.strictMono_castSucc.monotone
      have hOld := ih b hb i
      have hOld' : (∑ k : Fin n, if i.castSucc.val ≤ k.castSucc.val then flagGapCount a k.castSucc else 0) =
          a i.castSucc - a (Fin.last n).castSucc := hOld
      rw [hOld', ite_eq_left (show i.castSucc.val ≤ (Fin.last n).val from Nat.le_of_lt_succ i.isLt)]
      have hI : a (Fin.last n).castSucc ≤ a i.castSucc := ha (show i.castSucc ≤ (Fin.last n).castSucc from
        Nat.le_of_lt_succ i.isLt)
      have hLast : a (Fin.last (n+1)) ≤ a (Fin.last n).castSucc := ha (Fin.le_last _)
      change a i.castSucc - a (Fin.last n).castSucc +
        (a (Fin.last n).castSucc - a (Fin.last (n+1))) = _
      omega

private theorem prod_prefix_eq_prod_ite {R : Type*} [CommMonoid R] (u : Fin (n+1) → R) (k : Fin n) :
    (∏ i : Fin (k.val+1), u (Fin.castLE (Nat.succ_le_succ k.isLt.le) i)) =
      ∏ i : Fin (n+1), if i.val ≤ k.val then u i else 1 := by
  classical
  let e := Fin.castLEEmb (Nat.succ_le_succ k.isLt.le)
  have hSet : Finset.univ.map e = Finset.univ.filter (fun i : Fin (n+1) ↦ i.val ≤ k.val) := by
    ext i
    rw [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨j, _, rfl⟩
      exact ⟨Finset.mem_univ _, Nat.le_of_lt_succ j.isLt⟩
    · rintro ⟨_, hi⟩
      exact ⟨⟨i.val, Nat.lt_succ_of_le hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [← Finset.prod_filter, ← hSet, Finset.prod_map]
  rfl

private theorem prod_flagGapCount_character (a : Fin (n+1) → ℕ) (ha : Antitone a)
    (u : Fin (n+1) → ℂ) :
    (∏ k : Fin n, (∏ i : Fin (k.val+1), u (Fin.castLE (Nat.succ_le_succ k.isLt.le) i)) ^ flagGapCount a k) =
      ∏ i : Fin (n+1), u i ^ (a i - a (Fin.last n)) := by
  simp_rw [prod_prefix_eq_prod_ite, ← Finset.prod_pow]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  rw [← sum_flagGapCount_suffix a ha i, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro k _
  by_cases hik : i.val ≤ k.val <;> simp [hik]

variable {ι : Type*} [Fintype ι]

/-- For every flag the powers of leading minors rewrite to the
diagonal character with exponents given by the last-normalized list. -/
theorem flagPrefixCharacter_eq_partition (a : ι → Fin (n+1) → ℕ) (ha : ∀ s, Antitone (a s))
    (U : ι → Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    flagPrefixCharacter (r := fun p : ι × Fin n ↦ p.2.val+1)
        (fun p ↦ Nat.succ_le_succ p.2.isLt.le) (fun p ↦ flagGapCount (a p.1) p.2) (fun p ↦ U p.1) =
      ∏ s, ∏ i : Fin (n+1), U s i i ^ (a s i - a s (Fin.last n)) := by
  simp only [flagPrefixCharacter, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun s _ ↦ prod_flagGapCount_character (a s) (ha s) (fun i ↦ U s i i)

end QtSelection.LR.Horn
