import Mathlib.Data.Finsupp.Basic

/-!
# Horizontal stretching of hook-length data

A hook with arm `a` and leg `l < N` contributes its exponent at every stretched
hook length from `N * a + l + 1` through `N * a + l + N`. The adjacent
differences of these sums recover the original exponent table.
-/

namespace QtSelection

private def legEmbedding (N : ℕ) : ℕ × Fin N ↪ ℕ × ℕ where
  toFun p := (p.1, p.2)
  inj' := by
    intro x y h
    have hArm := congrArg (Prod.fst : ℕ × ℕ → ℕ) h
    have hLeg := congrArg (Prod.snd : ℕ × ℕ → ℕ) h
    exact Prod.ext hArm (Fin.eq_of_val_eq hLeg)

/-- Extend a table to all legs by assigning exponent zero outside the bounded range. -/
noncomputable def embedLegs {N : ℕ} (β : (ℕ × Fin N) →₀ ℤ) : (ℕ × ℕ) →₀ ℤ :=
  β.embDomain (legEmbedding N)

/-- Restrict a table of hook exponents to the legs shorter than the stretch factor. -/
noncomputable def restrictLegs (N : ℕ) (β : (ℕ × ℕ) →₀ ℤ) : (ℕ × Fin N) →₀ ℤ :=
  Finsupp.comapDomain (legEmbedding N) β (legEmbedding N).injective.injOn

@[simp] theorem restrictLegs_apply {N : ℕ} (β : (ℕ × ℕ) →₀ ℤ) (a : ℕ) (l : Fin N) :
    restrictLegs N β (a, l) = β (a, l) := rfl

@[simp] theorem embedLegs_apply_lt {N : ℕ} (β : (ℕ × Fin N) →₀ ℤ) (a l : ℕ)
    (hl : l < N) : embedLegs β (a, l) = β (a, ⟨l, hl⟩) :=
  Finsupp.embDomain_apply_self (legEmbedding N) β (a, ⟨l, hl⟩)

@[simp] theorem restrictLegs_embedLegs {N : ℕ} (β : (ℕ × Fin N) →₀ ℤ) :
    restrictLegs N (embedLegs β) = β :=
  Finsupp.comapDomain_embDomain (legEmbedding N) β

theorem embedLegs_restrictLegs {N : ℕ} (β : (ℕ × ℕ) →₀ ℤ)
    (hSupport : ∀ p ∈ β.support, p.2 < N) : embedLegs (restrictLegs N β) = β := by
  apply Finsupp.embDomain_comapDomain
  rintro ⟨a, l⟩ h
  exact ⟨(a, ⟨l, hSupport (a, l) h⟩), rfl⟩

private def stretchedIndex {N : ℕ} (p : ℕ × Fin N) : ℕ :=
  N * p.1 + p.2

private theorem stretchedIndex_injective (N : ℕ) :
    Function.Injective (stretchedIndex (N := N)) := by
  intro p q hpq
  have hLeg : (p.2 : ℕ) = (q.2 : ℕ) := by
    have hMod := congrArg (· % N) hpq
    simpa only [stretchedIndex, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt p.2.isLt, Nat.mod_eq_of_lt q.2.isLt] using hMod
  have hArm : p.1 = q.1 := by
    have hIndex : N * p.1 + (p.2 : ℕ) = N * q.1 + (q.2 : ℕ) := hpq
    rw [← hLeg] at hIndex
    exact Nat.mul_left_cancel (Nat.zero_lt_of_lt p.2.isLt) (Nat.add_right_cancel hIndex)
  exact Prod.ext hArm (Fin.eq_of_val_eq hLeg)

private def intervalIndicator (start width r : ℕ) : ℤ :=
  if start < r ∧ r ≤ start + width then 1 else 0

private theorem intervalIndicator_sub_succ {start width r : ℕ} (positive : 0 < width) :
    intervalIndicator start width r - intervalIndicator start width (r + 1) =
      (if start + width = r then 1 else 0) - (if start = r then 1 else 0) := by
  unfold intervalIndicator
  split_ifs <;> omega

/-- Stretched hook-length data, indexed by the hook length. -/
def stretchedPhi {N : ℕ} (β : (ℕ × Fin N) →₀ ℤ) (r : ℕ) : ℤ :=
  ∑ p ∈ β.support, β p * intervalIndicator (stretchedIndex p) N r

/-- The stretched hook-length sum at `r` is the sum of the exponents `β (a, l)` with
`N * a + l < r ≤ N * a + l + N`. -/
theorem stretchedPhi_eq_sum {N : ℕ} (β : (ℕ × Fin N) →₀ ℤ) (r : ℕ) :
    stretchedPhi β r =
      ∑ p ∈ β.support, if N * p.1 + (p.2 : ℕ) < r ∧ r ≤ N * p.1 + (p.2 : ℕ) + N
        then β p else 0 := by
  unfold stretchedPhi
  apply Finset.sum_congr rfl
  intro p _
  change β p * (if N * p.1 + (p.2 : ℕ) < r ∧ r ≤ N * p.1 + (p.2 : ℕ) + N
    then 1 else 0) = _
  split_ifs <;> simp

@[simp] theorem stretchedPhi_zero {N : ℕ} (β : (ℕ × Fin N) →₀ ℤ) :
    stretchedPhi β 0 = 0 := by
  simp [stretchedPhi, intervalIndicator]

/-- A hook length in the replicated interval determines a unique offset. -/
theorem sum_replication_offsets (start width r : ℕ) (value : ℤ) :
    (∑ e ∈ Finset.range width, if start + e + 1 = r then value else 0) =
      if start < r ∧ r ≤ start + width then value else 0 := by
  by_cases hr : start < r ∧ r ≤ start + width
  · let e₀ := r - (start + 1)
    have he₀ : e₀ < width := by dsimp [e₀]; omega
    have hAt : start + e₀ + 1 = r := by dsimp [e₀]; omega
    rw [ite_eq_left hr, Finset.sum_eq_single e₀, ite_eq_left hAt]
    · intro e _ he
      exact ite_eq_right (fun h => he (by omega))
    · intro h
      exact (h (Finset.mem_range.mpr he₀)).elim
  · rw [ite_eq_right hr]
    apply Finset.sum_eq_zero
    intro e he
    exact ite_eq_right (fun h => hr (by have := Finset.mem_range.mp he; omega))

/-- Filtering the replicated hook lengths by the desired length gives the staircase
sum, as used in the implication from horizontal replication to property (R). -/
theorem stretchedPhi_eq_sum_offsets {N : ℕ} (β : (ℕ × Fin N) →₀ ℤ) (r : ℕ) :
    stretchedPhi β r =
      ∑ p ∈ β.support, ∑ e ∈ Finset.range N,
        if N * p.1 + (p.2 : ℕ) + e + 1 = r then β p else 0 := by
  rw [stretchedPhi_eq_sum]
  refine Finset.sum_congr rfl (fun p _ ↦ ?_)
  rw [sum_replication_offsets]

/-- The preceding arm exponent for the given leg, with arm `-1` set to zero. -/
def previousExponent {N : ℕ} (β : (ℕ × Fin N) →₀ ℤ) (a : ℕ) (l : Fin N) : ℤ :=
  match a with
  | 0 => 0
  | a + 1 => β (a, l)

@[simp] theorem previousExponent_zero {N : ℕ} (β : (ℕ × Fin N) →₀ ℤ) (l : Fin N) :
    previousExponent β 0 l = 0 := rfl

@[simp] theorem previousExponent_succ {N : ℕ} (β : (ℕ × Fin N) →₀ ℤ) (a : ℕ) (l : Fin N) :
    previousExponent β (a + 1) l = β (a, l) := rfl

private theorem sum_at_stretchedIndex {N : ℕ} (β : (ℕ × Fin N) →₀ ℤ) (target : ℕ × Fin N) :
    (∑ p ∈ β.support, if stretchedIndex p = stretchedIndex target then β p else 0) =
      β target := by
  simpa only [(stretchedIndex_injective N).eq_iff, Finsupp.sum] using
    β.sum_ite_self_eq' target

/-- The staircase lemma. Each adjacent difference removes the exponent at its left
endpoint and adds the exponent from the preceding arm. -/
theorem stretchedPhi_sub_succ {N : ℕ} (β : (ℕ × Fin N) →₀ ℤ) (a : ℕ) (l : Fin N) :
    stretchedPhi β (N * a + (l : ℕ)) - stretchedPhi β (N * a + (l : ℕ) + 1) =
      previousExponent β a l - β (a, l) := by
  change stretchedPhi β (stretchedIndex (a, l)) -
      stretchedPhi β (stretchedIndex (a, l) + 1) = _
  simp only [stretchedPhi, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ p ∈ β.support,
        ((if stretchedIndex p + N = stretchedIndex (a, l) then β p else 0) -
          (if stretchedIndex p = stretchedIndex (a, l) then β p else 0)) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← mul_sub, intervalIndicator_sub_succ (Nat.zero_lt_of_lt l.isLt)]
      split_ifs <;> simp
    _ = _ := by
      rw [Finset.sum_sub_distrib, sum_at_stretchedIndex]
      cases a with
      | zero =>
        congr 1
        apply Finset.sum_eq_zero
        intro p _
        have hIndex : stretchedIndex p + N ≠ stretchedIndex (0, l) := by
          simp only [stretchedIndex, Nat.mul_zero, Nat.zero_add]
          have hLeg := l.isLt
          omega
        simp [hIndex]
      | succ a =>
        congr 1
        have hIndex : stretchedIndex (a + 1, l) = stretchedIndex (a, l) + N := by
          simp [stretchedIndex, Nat.mul_succ, Nat.add_right_comm]
        simp_rw [hIndex, Nat.add_right_cancel_iff]
        exact sum_at_stretchedIndex β (a, l)

/-- All exponents in a leg are recovered by summing the reverse jumps from arm zero. -/
theorem sum_differences_eq_exponent {N : ℕ} (β : (ℕ × Fin N) →₀ ℤ)
    (φ : ℕ → ℤ)
    (jumps : ∀ a (l : Fin N), φ (N * a + (l : ℕ)) - φ (N * a + (l : ℕ) + 1) =
      previousExponent β a l - β (a, l))
    (a : ℕ) (l : Fin N) :
    (∑ u ∈ Finset.range (a + 1), (φ (N * u + (l : ℕ) + 1) - φ (N * u + (l : ℕ)))) =
      β (a, l) := by
  have difference (u : ℕ) :
      φ (N * u + (l : ℕ) + 1) - φ (N * u + (l : ℕ)) =
        previousExponent β (u + 1) l - previousExponent β u l := by
    rw [previousExponent_succ]
    simpa only [neg_sub] using congrArg Neg.neg (jumps u l)
  simp_rw [difference]
  simpa only [previousExponent_succ, previousExponent_zero, sub_zero] using
    Finset.sum_range_sub (fun u ↦ previousExponent β u l) (a + 1)

/-- Exponent inversion for the tableau of stretched hook-length sums. -/
theorem sum_stretchedPhi_differences {N : ℕ} (β : (ℕ × Fin N) →₀ ℤ) (a : ℕ) (l : Fin N) :
    (∑ u ∈ Finset.range (a + 1),
      (stretchedPhi β (N * u + (l : ℕ) + 1) - stretchedPhi β (N * u + (l : ℕ)))) =
      β (a, l) :=
  sum_differences_eq_exponent β (stretchedPhi β) (stretchedPhi_sub_succ β) a l

/-- A sequence vanishing at zero is the stretched sequence if it has the expected
adjacent differences. Each difference determines the next term from the previous
one, so the claim follows by induction on the index. -/
theorem eq_stretchedPhi_of_differences {N : ℕ} (hN : 0 < N) (β : (ℕ × Fin N) →₀ ℤ)
    (φ : ℕ → ℤ) (hZero : φ 0 = 0)
    (jumps : ∀ a (l : Fin N), φ (N * a + (l : ℕ)) - φ (N * a + (l : ℕ) + 1) =
      previousExponent β a l - β (a, l)) :
    φ = stretchedPhi β := by
  have difference (r : ℕ) : φ (r + 1) - φ r =
      stretchedPhi β (r + 1) - stretchedPhi β r := by
    let l : Fin N := ⟨r % N, Nat.mod_lt r hN⟩
    have hIndex : N * (r / N) + (l : ℕ) = r := Nat.div_add_mod r N
    have h := (jumps (r / N) l).trans (stretchedPhi_sub_succ β (r / N) l).symm
    rw [hIndex] at h
    omega
  funext r
  induction r with
  | zero => rw [hZero, stretchedPhi_zero]
  | succ r ih => have := difference r; omega

end QtSelection
