import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import QtSelection.Diagram

/-!
# Traces of the diagonal blocks at the contents

The cells of one hook in the three diagrams are indexed by a finite type with
a role and a content for each index. Two output cells with the same content
are equal. The matrix `raise` is `K`, `lower` is its inverse, and `shift` is
the map `J` to the transposed triple, whose cells are identified with the
cells of the given triple. Transposition changes the sign of the contents.
-/

namespace QtSelection.ContentRule

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → Role) (c : ι → ℤ)

/-- The output cell `u` has the largest content among the output cells whose
content is less than the one of `s`. For an output cell `s`, it is the next
cell below. -/
def IsNext (s u : ι) : Prop :=
  r u = .output ∧ c u < c s ∧ ∀ t, r t = .output → c t < c s → c t ≤ c u

instance (s u : ι) : Decidable (IsNext r c s u) := by unfold IsNext; infer_instance

/-- The output cell `u` is the first cell of the output. -/
def IsFirst (u : ι) : Prop := r u = .output ∧ ∀ t, r t = .output → c t ≤ c u

instance (u : ι) : Decidable (IsFirst r c u) := by unfold IsFirst; infer_instance

/-- The map `K`. An output cell also contributes to all cells of larger content. -/
def raise : Matrix ι ι ℤ :=
  .of fun t s ↦ if t = s ∨ (r s = .output ∧ c s < c t) then 1 else 0

/-- The inverse of `K`. -/
def lower : Matrix ι ι ℤ :=
  .of fun s u ↦ (if s = u then 1 else 0) - if IsNext r c s u then 1 else 0

/-- The map `J` to the readings of the transposed triple. -/
def shift : Matrix ι ι ℤ :=
  .of fun s u ↦ (if r s = .output then (if IsNext r c s u then 1 else 0) else if s = u then 1 else 0) -
    if IsFirst r c u then 1 else 0

/-- The map `B` between the blocks of opposite contents. -/
def blockMap : Matrix ι ι ℤ :=
  .of fun t s ↦ if r s = .output then (if c t = c s then -1 else 0) else if t = s then 1 else 0

/-- The trace of the diagonal block at the content `k`. -/
def blockTrace (M : Matrix ι ι ℤ) (k : ℤ) : ℤ := ∑ s with c s = k, M s s

variable {r c}

private theorem sum_isNext (hc : ∀ s t, r s = .output → r t = .output → c s = c t → s = t) (s t : ι) :
    ∑ u, (if IsNext r c s u then 1 else 0) * raise r c u t =
      if r t = .output ∧ c t < c s then 1 else 0 := by
  simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  split_ifs with h
  · obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun u ↦ r u = .output ∧ c u < c s) c ⟨t, by simpa using h⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hmax
    rw [show (Finset.univ.filter fun u ↦ IsNext r c s u) = {p} from ?_, Finset.sum_singleton]
    · have := hmax t h
      rcases this.lt_or_eq with h' | h'
      · simp [raise, h.1, h']
      · simp [raise, hc t p h.1 hp.1 h']
    · ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, hs, hu'⟩
        exact hc u p hu hp.1 (le_antisymm (hmax u ⟨hu, hs⟩) (hu' p hp.1 hp.2))
      · rintro rfl
        exact ⟨hp.1, hp.2, fun t ht hts ↦ hmax t ⟨ht, hts⟩⟩
  · refine Finset.sum_eq_zero fun u hu ↦ ?_
    replace hu : IsNext r c s u := (Finset.mem_filter.mp hu).2
    simp only [raise, of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
    rintro (rfl | ⟨ht, htu⟩)
    · exact h ⟨hu.1, hu.2.1⟩
    · exact h ⟨ht, htu.trans hu.2.1⟩

private theorem sum_isFirst (hc : ∀ s t, r s = .output → r t = .output → c s = c t → s = t) (t : ι) :
    ∑ u, (if IsFirst r c u then 1 else 0) * raise r c u t = if r t = .output then 1 else 0 := by
  simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  split_ifs with h
  · obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun u ↦ r u = .output) c ⟨t, by simpa using h⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hmax
    rw [show (Finset.univ.filter fun u ↦ IsFirst r c u) = {p} from ?_, Finset.sum_singleton]
    · rcases (hmax t h).lt_or_eq with h' | h'
      · simp [raise, h, h']
      · simp [raise, hc t p h hp h']
    · ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, hu'⟩
        exact hc u p hu hp (le_antisymm (hmax u hu) (hu' p hp))
      · rintro rfl
        exact ⟨hp, fun t ht ↦ hmax t ht⟩
  · refine Finset.sum_eq_zero fun u hu ↦ ?_
    replace hu : IsFirst r c u := (Finset.mem_filter.mp hu).2
    simp only [raise, of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
    rintro (rfl | ⟨ht, -⟩)
    · exact h hu.1
    · exact h ht

theorem lower_mul_raise (hc : ∀ s t, r s = .output → r t = .output → c s = c t → s = t) :
    lower r c * raise r c = 1 := by
  ext s t
  simp only [mul_apply, lower, of_apply, sub_mul, Finset.sum_sub_distrib, sum_isNext hc]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, raise,
    of_apply, one_apply]
  by_cases h : s = t
  · subst h; simp
  · simp [h]

theorem raise_mul_lower (hc : ∀ s t, r s = .output → r t = .output → c s = c t → s = t) :
    raise r c * lower r c = 1 := mul_eq_one_comm.mp (lower_mul_raise hc)

/-- The identity `J K = K' B`. -/
theorem shift_mul_raise (hc : ∀ s t, r s = .output → r t = .output → c s = c t → s = t) :
    shift r c * raise r c = raise r (fun s ↦ -c s) * blockMap r c := by
  ext s t
  have h₁ : (shift r c * raise r c) s t =
      (if r s = .output then (if r t = .output ∧ c t < c s then 1 else 0) else raise r c s t) -
        if r t = .output then 1 else 0 := by
    simp only [mul_apply, shift, of_apply, sub_mul, Finset.sum_sub_distrib, sum_isFirst hc]
    congr 1
    split_ifs with h
    · exact (sum_isNext hc s t).trans (by simp_all)
    · exact (sum_isNext hc s t).trans (by simp_all)
    · simp
  rw [h₁, mul_apply]
  by_cases ht : r t = .output
  · simp only [blockMap, of_apply, ht, ite_true, mul_ite, mul_neg, mul_one, mul_zero,
      ← Finset.sum_filter, Finset.sum_neg_distrib, true_and]
    have h₂ : ∑ u with c u = c t, raise r (fun s ↦ -c s) s u = if c s ≤ c t then 1 else 0 := by
      split_ifs with h
      · rcases h.lt_or_eq with h | h
        · rw [Finset.sum_eq_single_of_mem t (by simp)]
          · simp [raise, ht, h]
          · intro u hu hut
            have hu : c u = c t := (Finset.mem_filter.mp hu).2
            have h₁ : s ≠ u := by rintro rfl; omega
            have h₂ : r u ≠ .output := fun h ↦ hut (hc u t h ht hu)
            simp [raise, h₁, h₂]
        · rw [Finset.sum_eq_single_of_mem s (by simp [h])]
          · simp [raise]
          · intro u hu hus
            have hu : c u = c t := (Finset.mem_filter.mp hu).2
            simp [raise, hus.symm, h, hu]
      · refine Finset.sum_eq_zero fun u hu ↦ ?_
        have hu : c u = c t := (Finset.mem_filter.mp hu).2
        have h₁ : s ≠ u := by rintro rfl; omega
        have h₂ : ¬ c s < c u := by omega
        simp [raise, h₁, h₂]
    rw [h₂]
    by_cases hs : r s = .output
    · simp only [hs, ite_true]
      split_ifs <;> omega
    · have hst : s ≠ t := by rintro rfl; exact hs ht
      simp only [raise, hs, hst, ht, of_apply, ite_false, false_or, true_and]
      split_ifs <;> omega
  · simp only [blockMap, of_apply, ht, ite_false, false_and, sub_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, raise, or_false]
    split_ifs with h₁ h₂ <;> simp_all

theorem blockMap_mul_self (hc : ∀ s t, r s = .output → r t = .output → c s = c t → s = t) :
    blockMap r c * blockMap r c = 1 := by
  ext s t
  by_cases ht : r t = .output
  · have h : ∀ u, blockMap r c s u * blockMap r c u t =
        (if u = t then (if c s = c t then 1 else 0) else 0) -
          if u = s then (if c s = c t ∧ s ≠ t then 1 else 0) else 0 := by
      intro u
      by_cases hut : u = t
      · subst hut
        simp only [blockMap, of_apply, ht, ite_true]
        split_ifs <;> simp_all
      · have hu : c u = c t → r u ≠ .output := fun h hu ↦ hut (hc u t hu ht h)
        simp only [blockMap, of_apply, ht, ite_true, hut, ite_false]
        by_cases hus : u = s
        · subst hus
          by_cases hct : c u = c t
          · simp [hu hct, hct, hut]
          · simp [hct]
        · by_cases hct : c u = c t
          · simp [hu hct, hct, hus, Ne.symm hus]
          · simp [hct, hus]
    simp only [mul_apply, h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      one_apply]
    split_ifs <;> simp_all
  · simp only [mul_apply, blockMap, ht, of_apply, ite_false, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_apply]

theorem blockMap_commute_block (k : ℤ) :
    diagonal (fun s ↦ if c s = k then 1 else 0) * blockMap r c =
      blockMap r c * diagonal (fun s ↦ if c s = k then 1 else 0) := by
  ext s t
  simp only [diagonal_mul, mul_diagonal, blockMap, of_apply]
  split_ifs <;> simp_all

theorem blockTrace_eq_trace (M : Matrix ι ι ℤ) (k : ℤ) :
    blockTrace c M k = trace (diagonal (fun s ↦ if c s = k then 1 else 0) * M) := by
  simp [blockTrace, trace, Finset.sum_filter]

/-- Transposition replaces the trace of the block at `k` by the number of
remaining cells of this content. -/
theorem blockTrace_transpose (hc : ∀ s t, r s = .output → r t = .output → c s = c t → s = t)
    {P P' : Matrix ι ι ℤ} (h : P' * shift r c = shift r c * (1 - P)) (k : ℤ) :
    blockTrace (fun s ↦ -c s) (lower r (fun s ↦ -c s) * P' * raise r (fun s ↦ -c s)) (-k) =
      (Finset.univ.filter fun s ↦ c s = k).card - blockTrace c (lower r c * P * raise r c) k := by
  have hc' : ∀ s t, r s = .output → r t = .output → -c s = -c t → s = t :=
    fun s t hs ht h ↦ hc s t hs ht (neg_injective h)
  set K := raise r c
  set K' := raise r fun s ↦ -c s
  set L := lower r c
  set L' := lower r fun s ↦ -c s
  set B := blockMap r c
  set D : Matrix ι ι ℤ := diagonal fun s ↦ if c s = k then 1 else 0
  have hB : L' * P' * K' * B = B * (1 - L * P * K) := by
    calc
      _ = L' * P' * (K' * B) := by simp only [Matrix.mul_assoc]
      _ = L' * (P' * shift r c) * K := by rw [← shift_mul_raise hc]; simp only [Matrix.mul_assoc]; rfl
      _ = L' * (shift r c * K) * (L * (1 - P) * K) := by
        rw [h]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc K L, raise_mul_lower hc, Matrix.one_mul]
      _ = B * (L * (1 - P) * K) := by
        rw [shift_mul_raise hc, ← Matrix.mul_assoc L', lower_mul_raise hc', Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, lower_mul_raise hc]
  have hM : L' * P' * K' = B * (1 - L * P * K) * B := by
    rw [← hB, Matrix.mul_assoc _ B B, (blockMap_mul_self hc : B * B = 1), Matrix.mul_one]
  have hb (M : Matrix ι ι ℤ) : blockTrace (fun s ↦ -c s) M (-k) = blockTrace c M k := by
    simp [blockTrace]
  rw [hb, hM, blockTrace_eq_trace, ← Matrix.mul_assoc, ← Matrix.mul_assoc, blockMap_commute_block,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, blockMap_mul_self hc, Matrix.one_mul,
    Matrix.mul_sub, Matrix.trace_sub, ← blockTrace_eq_trace, ← blockTrace_eq_trace]
  simp [blockTrace]

/-- The block traces add up to the trace. -/
theorem sum_blockTrace (hc : ∀ s t, r s = .output → r t = .output → c s = c t → s = t)
    (P : Matrix ι ι ℤ) :
    ∑ k ∈ Finset.univ.image c, blockTrace c (lower r c * P * raise r c) k = trace P := by
  unfold blockTrace
  rw [Finset.sum_fiberwise_of_maps_to fun s _ ↦ Finset.mem_image_of_mem c (Finset.mem_univ s)]
  change trace (lower r c * P * raise r c) = _
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, raise_mul_lower hc, Matrix.one_mul]

end QtSelection.ContentRule
