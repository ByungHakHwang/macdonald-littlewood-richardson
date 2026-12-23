import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin

/-!
# Index chains for the successive Pieri degenerations

Use decreasing flag indices as in Sottile's deformation. The predecessor
of an enlarged interlacing sequence is obtained by removing one unit at
its first changed position. This gives the unique branch history.
-/

namespace QtSelection.LR.Horn

variable {r : ℕ}

/-- The interval at one enlarged position ends before the preceding
original position. -/
def PieriInterlacing (a b : Fin r → ℕ) : Prop :=
  (∀ i, a i ≤ b i) ∧ ∀ i j, i < j → b j < a i

/-- The first position enlarged from the original sequence. -/
def FirstPieriChange (a b : Fin r → ℕ) (i : Fin r) : Prop :=
  a i < b i ∧ ∀ j < i, a j = b j

/-- Advance one chosen position by one unit. -/
def pieriIncrement (b : Fin r → ℕ) (i : Fin r) : Fin r → ℕ :=
  fun j ↦ b j + if j = i then 1 else 0

theorem PieriInterlacing.strictAnti {a b : Fin r → ℕ} (h : PieriInterlacing a b) :
    StrictAnti b := fun _ _ hij ↦ (h.2 _ _ hij).trans_le (h.1 _)

theorem FirstPieriChange.index_eq {a b : Fin r → ℕ} {i j : Fin r}
    (hi : FirstPieriChange a b i) (hj : FirstPieriChange a b j) : i = j := by
  refine le_antisymm (le_of_not_gt fun h ↦ ?_) (le_of_not_gt fun h ↦ ?_)
  · exact hj.1.ne (hi.2 j h)
  · exact hi.1.ne (hj.2 i h)

theorem exists_firstPieriChange {a b : Fin r → ℕ} (h : PieriInterlacing a b) (hne : b ≠ a) :
    ∃ i, FirstPieriChange a b i := by
  classical
  let S := Finset.univ.filter fun i : Fin r ↦ a i < b i
  have hS : S.Nonempty := by
    by_contra! hEmpty
    apply hne
    funext i
    refine le_antisymm (le_of_not_gt fun hlt ↦ ?_) (h.1 i)
    have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
    rw [hEmpty] at hm
    exact Finset.notMem_empty i hm
  let i := S.min' hS
  refine ⟨i, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2, fun j hj ↦ ?_⟩
  exact le_antisymm (h.1 j) (le_of_not_gt fun hlt ↦
    hj.not_ge (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)))

/-- Incrementing a position preserves the strip precisely when it still
ends before all preceding original positions. -/
theorem pieriInterlacing_increment_iff {a b : Fin r → ℕ} (h : PieriInterlacing a b) (i : Fin r) :
    PieriInterlacing a (pieriIncrement b i) ↔ ∀ j < i, b i + 1 < a j := by
  constructor
  · intro g j hj
    simpa [pieriIncrement] using g.2 j i hj
  · intro g
    refine ⟨fun j ↦ (h.1 j).trans (Nat.le_add_right _ _), ?_⟩
    intro j k hjk
    by_cases hk : k = i
    · subst k
      simpa [pieriIncrement] using g j hjk
    · simpa [pieriIncrement, hk] using h.2 j k hjk

/-- If the increment occurs no later than any existing change, it is
the first changed position of the new sequence. -/
theorem firstPieriChange_increment {a b : Fin r → ℕ} {i : Fin r}
    (h : PieriInterlacing a b) (hi : ∀ j < i, a j = b j) :
    FirstPieriChange a (pieriIncrement b i) i := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · simp only [pieriIncrement, ite_true]
    exact Nat.lt_succ_of_le (h.1 i)
  · simpa [pieriIncrement, hj.ne] using hi j hj

/-- A shift in the truncated word, at or before its first change, is an
admissible branch for the original word whenever its new gap is strict. -/
theorem pieriInterlacing_increment_of_gap_before_first {a b : Fin r → ℕ} {i j : Fin r}
    (h : PieriInterlacing a b) (hj : FirstPieriChange a b j) (hij : i ≤ j)
    (hGap : ∀ k < i, b i + 1 < b k) :
    PieriInterlacing a (pieriIncrement b i) ∧ FirstPieriChange a (pieriIncrement b i) i := by
  have hPre (k : Fin r) (hk : k < i) : a k = b k := hj.2 k (hk.trans_le hij)
  refine ⟨(pieriInterlacing_increment_iff h i).mpr ?_, firstPieriChange_increment h hPre⟩
  intro k hk
  rw [hPre k hk]
  exact hGap k hk

/-- Every nontrivial strip has precisely one predecessor whose increment
occurs at the first changed position of the new strip. -/
theorem existsUnique_pieriPredecessor {a c : Fin r → ℕ}
    (h : PieriInterlacing a c) (hne : c ≠ a) :
    ∃! b : Fin r → ℕ, PieriInterlacing a b ∧
      ∃ i, FirstPieriChange a c i ∧ pieriIncrement b i = c := by
  classical
  obtain ⟨i, hi⟩ := exists_firstPieriChange h hne
  let b (j : Fin r) := c j - if j = i then 1 else 0
  have hb : PieriInterlacing a b := by
    refine ⟨fun j ↦ ?_, fun j k hjk ↦ (Nat.sub_le _ _).trans_lt (h.2 j k hjk)⟩
    by_cases hj : j = i
    · subst j
      simp only [b, ite_true]
      have hlt := hi.1
      omega
    · simpa [b, hj] using h.1 j
  have hInc : pieriIncrement b i = c := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [pieriIncrement, b, ite_true]
      exact Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt hi.1))
    · simp [pieriIncrement, b, hj]
  refine ⟨b, ⟨hb, i, hi, hInc⟩, ?_⟩
  rintro b' ⟨_, j, hj, hjInc⟩
  have hji := hi.index_eq hj
  subst j
  funext k
  have hk := congrFun hjInc k
  change b' k + (if k = i then 1 else 0) = c k at hk
  dsimp only [b]
  omega

/-- Each branch step adds one to the total of the chosen flag indices. -/
theorem sum_pieriIncrement (b : Fin r → ℕ) (i : Fin r) :
    (∑ j, pieriIncrement b i j) = (∑ j, b j) + 1 := by
  simp only [pieriIncrement, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

end QtSelection.LR.Horn
