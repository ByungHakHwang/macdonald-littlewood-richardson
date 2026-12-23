module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Pivots of a flag of subspaces

The rows are taken in a fixed order. This file proves the linear algebra statement for any field and
any finite ordered set of rows.
-/

@[expose] public section

namespace QtSelection
namespace Pivots

variable {K : Type*} [Field K] {n : ℕ}

/-- A row is a pivot if a vector is one there and zero at all preceding rows. -/
def IsPivot (W : Submodule K (Fin n → K)) (i : Fin n) : Prop :=
  ∃ v ∈ W, v i = 1 ∧ ∀ j : Fin n, j < i → v j = 0

theorem IsPivot.mono {U W : Submodule K (Fin n → K)} {i : Fin n}
    (h : U ≤ W) : IsPivot U i → IsPivot W i := by
  rintro ⟨v, hv, hi, hz⟩
  exact ⟨v, h hv, hi, hz⟩

@[simp] theorem isPivot_top (i : Fin n) : IsPivot (⊤ : Submodule K (Fin n → K)) i := by
  refine ⟨Pi.single i 1, Submodule.mem_top, Pi.single_eq_same .., ?_⟩
  intro j hj
  exact Pi.single_eq_of_ne hj.ne 1

@[simp] theorem not_isPivot_bot (i : Fin n) : ¬ IsPivot (⊥ : Submodule K (Fin n → K)) i := by
  rintro ⟨v, hv, hi, _⟩
  rw [(Submodule.mem_bot K).mp hv] at hi
  exact zero_ne_one hi

/-- Vectors in the subspace which vanish at all rows before the given index. -/
def zeroBefore (W : Submodule K (Fin n → K)) (k : ℕ) : Submodule K (Fin n → K) where
  carrier := {v | v ∈ W ∧ ∀ i : Fin n, i.val < k → v i = 0}
  zero_mem' := ⟨W.zero_mem, fun _ _ ↦ rfl⟩
  add_mem' := fun ⟨hv, hvz⟩ ⟨hw, hwz⟩ ↦
    ⟨W.add_mem hv hw, fun i hi ↦ by simp [hvz i hi, hwz i hi]⟩
  smul_mem' := fun c _ ⟨hv, hvz⟩ ↦
    ⟨W.smul_mem c hv, fun i hi ↦ by simp [hvz i hi]⟩

@[simp] theorem mem_zeroBefore {W : Submodule K (Fin n → K)} {k : ℕ} {v : Fin n → K} :
    v ∈ zeroBefore W k ↔ v ∈ W ∧ ∀ i : Fin n, i.val < k → v i = 0 := Iff.rfl

@[simp] theorem zeroBefore_zero (W : Submodule K (Fin n → K)) : zeroBefore W 0 = W := by
  ext v
  simp

@[simp] theorem zeroBefore_last (W : Submodule K (Fin n → K)) : zeroBefore W n = ⊥ := by
  ext v
  constructor
  · intro hv
    exact (Submodule.mem_bot K).mpr (funext fun i ↦ (mem_zeroBefore.mp hv).2 i i.isLt)
  · intro hv
    rw [(Submodule.mem_bot K).mp hv]
    exact (zeroBefore W n).zero_mem

private theorem zeroBefore_antitone (W : Submodule K (Fin n → K)) : Antitone (zeroBefore W) :=
  fun _ _ hj _ hv ↦ ⟨hv.1, fun i hi ↦ hv.2 i (hi.trans_le hj)⟩

private def coordinate (W : Submodule K (Fin n → K)) (i : Fin n) :
    zeroBefore W i.val →ₗ[K] K :=
  (LinearMap.proj i).comp (zeroBefore W i.val).subtype

private theorem one_mem_range_coordinate (W : Submodule K (Fin n → K)) (i : Fin n) :
    1 ∈ LinearMap.range (coordinate W i) ↔ IsPivot W i := by
  constructor
  · rintro ⟨⟨v, hv, hz⟩, hi⟩
    exact ⟨v, hv, hi, hz⟩
  · rintro ⟨v, hv, hi, hz⟩
    exact ⟨⟨v, hv, hz⟩, hi⟩

private theorem finrank_range_coordinate (W : Submodule K (Fin n → K)) (i : Fin n)
    [Decidable (IsPivot W i)] :
    Module.finrank K (LinearMap.range (coordinate W i)) = if IsPivot W i then 1 else 0 := by
  by_cases hp : IsPivot W i
  · have heq : LinearMap.range (coordinate W i) = ⊤ := by
      apply top_unique
      intro x _
      have h₁ := (one_mem_range_coordinate W i).mpr hp
      simpa [smul_eq_mul] using (LinearMap.range (coordinate W i)).smul_mem x h₁
    rw [heq, finrank_top, CommSemiring.finrank_self, ite_eq_left hp]
  · have heq : LinearMap.range (coordinate W i) = ⊥ := by
      apply bot_unique
      intro x hx
      apply (Submodule.mem_bot K).mpr
      by_contra hx₀
      apply hp
      apply (one_mem_range_coordinate W i).mp
      simpa [smul_eq_mul, inv_mul_cancel₀ hx₀] using
        (LinearMap.range (coordinate W i)).smul_mem x⁻¹ hx
    rw [heq, finrank_bot, ite_eq_right hp]

private theorem finrank_ker_coordinate (W : Submodule K (Fin n → K)) (i : Fin n) :
    Module.finrank K (LinearMap.ker (coordinate W i)) =
      Module.finrank K (zeroBefore W (i.val + 1)) := by
  let f : zeroBefore W (i.val + 1) →ₗ[K] zeroBefore W i.val :=
    Submodule.inclusion (zeroBefore_antitone W (Nat.le_succ _))
  have hf : LinearMap.range f = LinearMap.ker (coordinate W i) := by
    ext v
    constructor
    · rintro ⟨⟨u, hu⟩, rfl⟩
      change u i = 0
      exact hu.2 i (Nat.lt_succ_self _)
    · intro hv
      change v.val i = 0 at hv
      refine ⟨⟨v.val, v.property.1, ?_⟩, rfl⟩
      intro j hj
      rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hji | hji
      · exact v.property.2 j hji
      · rwa [Fin.ext hji]
  rw [← hf]
  exact LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _)

private theorem finrank_zeroBefore_step (W : Submodule K (Fin n → K)) (i : Fin n)
    [Decidable (IsPivot W i)] :
    (if IsPivot W i then 1 else 0) + Module.finrank K (zeroBefore W (i.val + 1)) =
      Module.finrank K (zeroBefore W i.val) := by
  rw [← finrank_range_coordinate W i, ← finrank_ker_coordinate W i]
  exact LinearMap.finrank_range_add_finrank_ker (coordinate W i)

/-- The pivot count is the dimension of the subspace. -/
theorem card_pivots (W : Submodule K (Fin n → K)) [DecidablePred (IsPivot W)] :
    (Finset.univ.filter (IsPivot W)).card = Module.finrank K W := by
  have sum_equal :
      ∑ i : Fin n, ((if IsPivot W i then 1 else 0) : ℕ) +
          ∑ i : Fin n, Module.finrank K (zeroBefore W (i.val + 1)) =
        ∑ i : Fin n, Module.finrank K (zeroBefore W i.val) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ finrank_zeroBefore_step W i
  let d (j : ℕ) := Module.finrank K (zeroBefore W j)
  have telescope : d 0 + ∑ i : Fin n, d (i.val + 1) =
      (∑ i : Fin n, d i.val) + d n := by
    simpa [Fin.sum_univ_succ, Fin.sum_univ_castSucc] using
      (Fin.sum_univ_succ fun i : Fin (n + 1) ↦ d i.val).symm.trans
        (Fin.sum_univ_castSucc fun i : Fin (n + 1) ↦ d i.val)
  have hn : d n = 0 := by dsimp [d]; rw [zeroBefore_last, finrank_bot]
  have h0 : d 0 = Module.finrank K W := by dsimp [d]; rw [zeroBefore_zero]
  rw [h0, hn, add_zero] at telescope
  rw [Finset.card_filter]
  exact Nat.add_right_cancel (sum_equal.trans telescope.symm)

/-- In a descending flag starting at the full space and terminating at zero,
the stages at which each row is a pivot form an initial segment. -/
theorem exists_pivot_cut (W : ℕ → Submodule K (Fin n → K)) (hW : Antitone W)
    (hstart : W 0 = ⊤) {stop : ℕ} (hstop : W stop = ⊥) (i : Fin n) :
    ∃ k < stop, ∀ j, IsPivot (W j) i ↔ j ≤ k := by
  classical
  have hnone : ∃ j, ¬ IsPivot (W j) i := ⟨stop, hstop ▸ not_isPivot_bot i⟩
  have hzero : IsPivot (W 0) i := hstart.symm ▸ isPivot_top i
  have hmpos := (Nat.find_pos hnone).mpr (fun h ↦ h hzero)
  have hbound := Nat.find_min' hnone (hstop ▸ not_isPivot_bot i)
  have hsucc : (Nat.find hnone - 1).succ = Nat.find hnone := Nat.sub_add_cancel hmpos
  refine ⟨Nat.find hnone - 1, (Nat.sub_lt hmpos Nat.one_pos).trans_le hbound, fun j ↦ ?_⟩
  rw [← Nat.lt_succ_iff, hsucc]
  exact ⟨fun hj ↦ lt_of_not_ge (fun h ↦ Nat.find_spec hnone (hj.mono (hW h))),
    fun hj ↦ not_not.mp (Nat.find_min hnone hj)⟩

/-- Free rows and forced nonpivot rows bound the pivot cuts. Counting the cut
sites recovers the dimensions of the flag after removing the free coordinates. -/
theorem exists_bounded_pivot_cuts (W : ℕ → Submodule K (Fin n → K)) (hW : Antitone W)
    (hstart : W 0 = ⊤) {stop : ℕ} (hstop : W stop = ⊥) (L R : Fin n → ℕ)
    (hfree : ∀ i j, j ≤ L i → IsPivot (W j) i)
    (hforced : ∀ i j, R i < j → ¬ IsPivot (W j) i) :
    ∃ cut : Fin n → ℕ, (∀ i, L i ≤ cut i ∧ cut i ≤ R i) ∧
      ∀ j, (Finset.univ.filter fun i ↦ L i < j ∧ j ≤ cut i).card +
        (Finset.univ.filter fun i ↦ j ≤ L i).card = Module.finrank K (W j) := by
  classical
  choose cut _ hcut using fun i ↦ exists_pivot_cut W hW hstart hstop i
  refine ⟨cut, fun i ↦ ⟨(hcut i (L i)).mp (hfree i _ le_rfl), ?_⟩, fun j ↦ ?_⟩
  · by_contra! hi
    exact hforced i (cut i) hi ((hcut i _).mpr le_rfl)
  · have hpivots : Finset.univ.filter (IsPivot (W j)) =
        (Finset.univ.filter fun i ↦ L i < j ∧ j ≤ cut i) ∪
        (Finset.univ.filter fun i ↦ j ≤ L i) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hcut]
      by_cases hL : j ≤ L i
      · simp [hL, (hcut i j).mp (hfree i j hL)]
      · simp [hL, lt_of_not_ge hL]
    rw [← card_pivots, hpivots, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter.mpr (fun _ _ h h' ↦ h.1.not_ge h')

end Pivots
end QtSelection
