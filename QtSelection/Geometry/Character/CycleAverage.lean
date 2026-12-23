import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Permutation averages by cycle partition

The centralizer formula counts permutations with a given multiset of
nontrivial cycles. Reinstating the singleton cycles gives the usual
factor `z_ρ` and the corresponding weighted partition sum.
-/

namespace QtSelection.Geometry.Character

open scoped Nat

/-- The usual cycle centralizer factor, including the multiplicity of the part one. -/
def partitionZ {n : ℕ} (ρ : n.Partition) : ℕ :=
  ρ.parts.prod * ∏ r ∈ ρ.parts.toFinset, (ρ.parts.count r)!

theorem partitionZ_pos {n : ℕ} (ρ : n.Partition) : 0 < partitionZ ρ := by
  exact Nat.mul_pos (Multiset.prod_pos (fun _ hr => ρ.parts_pos hr))
    (Finset.prod_pos fun r _ => Nat.factorial_pos (ρ.parts.count r))

/-- The same centralizer factor as a product over all possible positive part sizes. -/
theorem partitionZ_eq_prod_Icc {n : ℕ} (ρ : n.Partition) :
    partitionZ ρ = ∏ r ∈ Finset.Icc 1 n, r ^ ρ.parts.count r * (ρ.parts.count r)! := by
  rw [partitionZ, Finset.prod_multiset_count, ← Finset.prod_mul_distrib]
  apply Finset.prod_subset
  · intro r hr
    have hm := Multiset.mem_toFinset.mp hr
    exact Finset.mem_Icc.mpr ⟨ρ.parts_pos hm, Nat.Partition.le_of_mem_parts hm⟩
  · intro r _ hr
    simp [Multiset.count_eq_zero.mpr (fun hm => hr (Multiset.mem_toFinset.mpr hm))]

private theorem partition_parts_restore_ones {n : ℕ} (ρ : n.Partition) :
    ρ.parts = (ρ.parts.filter (fun r => 2 ≤ r)) + Multiset.replicate (ρ.parts.count 1) 1 := by
  have hfilter : ρ.parts.filter (fun r => ¬ 2 ≤ r) = ρ.parts.filter (fun r => r = 1) := by
    apply Multiset.filter_congr
    intro r hr
    have hp := ρ.parts_pos hr
    omega
  rw [← Multiset.filter_eq' ρ.parts 1, ← hfilter]
  exact (Multiset.filter_add_not (fun r => 2 ≤ r) ρ.parts).symm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Every partition of the size of the index type occurs as a cycle partition. -/
theorem partition_surjective :
    Function.Surjective (fun σ : Equiv.Perm α => σ.partition) := by
  intro ρ
  let m := ρ.parts.filter (fun r => 2 ≤ r)
  have hparts : ρ.parts = m + Multiset.replicate (ρ.parts.count 1) 1 :=
    partition_parts_restore_ones ρ
  have hsum : m.sum + ρ.parts.count 1 = Fintype.card α := by
    calc
      _ = (m + Multiset.replicate (ρ.parts.count 1) 1).sum := by
        rw [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_one]
      _ = ρ.parts.sum := congrArg Multiset.sum hparts.symm
      _ = _ := ρ.parts_sum
  obtain ⟨σ, hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff α (m := m)).mpr
    ⟨by omega, fun r hr => (Multiset.mem_filter.mp hr).2⟩
  refine ⟨σ, Nat.Partition.ext ?_⟩
  rw [Equiv.Perm.parts_partition, ← Equiv.Perm.sum_cycleType, hσ]
  have hcount : Fintype.card α - m.sum = ρ.parts.count 1 := by omega
  rw [hcount]
  exact hparts.symm

private theorem factorial_product_restore_ones (m : Multiset ℕ) (h1 : 1 ∉ m) (k : ℕ) :
    (∏ r ∈ (m + Multiset.replicate k 1).toFinset,
      ((m + Multiset.replicate k 1).count r)!) =
      k ! * ∏ r ∈ m.toFinset, (m.count r)! := by
  by_cases hk : k = 0
  · simp [hk]
  have hs : (m + Multiset.replicate k 1).toFinset = insert 1 m.toFinset := by
    rw [Multiset.toFinset_add, Multiset.toFinset_replicate, ite_eq_right hk, Finset.union_comm,
      Finset.singleton_union]
  rw [hs, Finset.prod_insert (by simpa only [Multiset.mem_toFinset] using h1)]
  have hcount : (m + Multiset.replicate k 1).count 1 = k := by
    simp [Multiset.count_add, Multiset.count_eq_zero.mpr h1]
  rw [hcount]
  congr 1
  apply Finset.prod_congr rfl
  intro r hr
  have hr1 : 1 ≠ r := by
    intro hr'
    subst r
    exact h1 (Multiset.mem_toFinset.mp hr)
  simp [Multiset.count_add, Multiset.count_replicate, hr1]

/-- Including the one-cycles in the partition puts their multiplicity factor into
the same product as the other multiplicities. -/
theorem partitionZ_perm (σ : Equiv.Perm α) :
    partitionZ σ.partition =
      (Fintype.card α - σ.cycleType.sum)! * σ.cycleType.prod *
        ∏ r ∈ σ.cycleType.toFinset, (σ.cycleType.count r)! := by
  have h1 : 1 ∉ σ.cycleType := by
    intro h
    have := Equiv.Perm.two_le_of_mem_cycleType h
    omega
  rw [partitionZ, Equiv.Perm.parts_partition, ← Equiv.Perm.sum_cycleType,
    Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one,
    factorial_product_restore_ones σ.cycleType h1]
  ac_rfl

/-- The number of permutations with cycle partition `ρ`, multiplied by `z_ρ`,
is the factorial of the size of the index type. -/
theorem card_partition_fiber_mul_partitionZ (ρ : (Fintype.card α).Partition) :
    (Finset.univ.filter (fun σ : Equiv.Perm α => σ.partition = ρ)).card * partitionZ ρ =
      (Fintype.card α)! := by
  obtain ⟨σ, rfl⟩ := partition_surjective (α := α) ρ
  have hf : (Finset.univ.filter (fun τ : Equiv.Perm α => τ.partition = σ.partition)) =
      Finset.univ.filter (fun τ : Equiv.Perm α => τ.cycleType = σ.cycleType) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Equiv.Perm.partition_eq_of_isConj.symm.trans Equiv.Perm.isConj_iff_cycleType_eq
  rw [hf, partitionZ_perm, Equiv.Perm.card_of_cycleType_mul_eq]
  exact ite_eq_left ((Equiv.Perm.exists_with_cycleType_iff α).mp ⟨σ, rfl⟩)

private theorem cycleType_viaEmbedding {β : Type*} [Fintype β] [DecidableEq β]
    (σ : Equiv.Perm α) (e : α ↪ β) : (σ.viaEmbedding e).cycleType = σ.cycleType := by
  unfold Equiv.Perm.viaEmbedding
  exact @Equiv.Perm.cycleType_extendDomain α _ _ β _ _ (Set.range e)
    (fun b => Classical.propDecidable (b ∈ Set.range e)) (Equiv.ofInjective e e.injective) σ

/-- Relabeling the index type preserves all nontrivial cycle lengths. -/
theorem cycleType_permCongr {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (σ : Equiv.Perm α) : (e.permCongr σ).cycleType = σ.cycleType := by
  have h : e.permCongr σ = σ.viaEmbedding e.toEmbedding := by
    ext b
    obtain ⟨a, rfl⟩ := e.surjective b
    simpa only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.toEmbedding_apply] using
      (σ.viaEmbedding_apply e.toEmbedding a).symm
  rw [h, cycleType_viaEmbedding]

/-- The full cycle partition is unchanged when the index type is relabeled. -/
theorem partition_parts_permCongr {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (σ : Equiv.Perm α) :
    (e.permCongr σ).partition.parts = σ.partition.parts := by
  rw [Equiv.Perm.parts_partition, Equiv.Perm.parts_partition, ← Equiv.Perm.sum_cycleType,
    ← Equiv.Perm.sum_cycleType, cycleType_permCongr, Fintype.card_congr e]

/-- A permutation acting independently on two blocks has the sum of their cycle types. -/
theorem cycleType_sumCongr {β : Type*} [Fintype β] [DecidableEq β]
    (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    (Equiv.Perm.sumCongr σ τ).cycleType = σ.cycleType + τ.cycleType := by
  let L : Equiv.Perm (α ⊕ β) := σ.viaEmbedding Function.Embedding.inl
  let R : Equiv.Perm (α ⊕ β) := τ.viaEmbedding Function.Embedding.inr
  have hLl (a : α) : L (Sum.inl a) = Sum.inl (σ a) :=
    σ.viaEmbedding_apply Function.Embedding.inl a
  have hRr (b : β) : R (Sum.inr b) = Sum.inr (τ b) :=
    τ.viaEmbedding_apply Function.Embedding.inr b
  have hLr (b : β) : L (Sum.inr b) = Sum.inr b :=
    σ.viaEmbedding_apply_of_notMem Function.Embedding.inl _ (by rintro ⟨_, h⟩; cases h)
  have hRl (a : α) : R (Sum.inl a) = Sum.inl a :=
    τ.viaEmbedding_apply_of_notMem Function.Embedding.inr _ (by rintro ⟨_, h⟩; cases h)
  have hsplit : Equiv.Perm.sumCongr σ τ = L * R := by
    ext x
    cases x with
    | inl a => simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, Equiv.Perm.mul_apply, hRl, hLl]
    | inr b => simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.Perm.mul_apply, hRr, hLr]
  have hdisj : Equiv.Perm.Disjoint L R := by
    rw [Equiv.Perm.disjoint_iff_eq_or_eq]
    rintro (a | b)
    · exact Or.inr (hRl a)
    · exact Or.inl (hLr b)
  rw [hsplit, hdisj.cycleType_mul, cycleType_viaEmbedding, cycleType_viaEmbedding]

/-- The cycle partition of a two-block permutation is the union of the block partitions. -/
theorem partition_parts_sumCongr {β : Type*} [Fintype β] [DecidableEq β]
    (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    (Equiv.Perm.sumCongr σ τ).partition.parts = σ.partition.parts + τ.partition.parts := by
  simp only [Equiv.Perm.parts_partition, ← Equiv.Perm.sum_cycleType, cycleType_sumCongr,
    Fintype.card_sum, Multiset.sum_add]
  have hσ := Equiv.Perm.sum_cycleType_le σ
  have hτ := Equiv.Perm.sum_cycleType_le τ
  have hfixed : Fintype.card α + Fintype.card β - (σ.cycleType.sum + τ.cycleType.sum) =
      Fintype.card α - σ.cycleType.sum + (Fintype.card β - τ.cycleType.sum) := by omega
  rw [hfixed, Multiset.replicate_add]
  ac_rfl

variable {K V : Type*} [Field K] [CharZero K] [AddCommMonoid V] [Module K V]

/-- The uniform permutation average of a function of the cycle partition is the
partition sum weighted by the reciprocals of the centralizer factors. -/
theorem average_by_partition (ψ : (Fintype.card α).Partition → V) :
    (((Fintype.card α)! : K)⁻¹) • (∑ σ : Equiv.Perm α, ψ σ.partition) =
      ∑ ρ : (Fintype.card α).Partition, ((partitionZ ρ : K)⁻¹) • ψ ρ := by
  rw [← Finset.sum_fiberwise' Finset.univ (fun σ : Equiv.Perm α => σ.partition) ψ,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul K, smul_smul]
  apply congrArg (fun c : K => c • ψ ρ)
  have hfact : ((Fintype.card α)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hz : (partitionZ ρ : K) ≠ 0 := Nat.cast_ne_zero.mpr (partitionZ_pos ρ).ne'
  have hc : ((Finset.univ.filter (fun σ : Equiv.Perm α => σ.partition = ρ)).card : K) *
      (partitionZ ρ : K) = ((Fintype.card α)! : K) := by
    exact_mod_cast card_partition_fiber_mul_partitionZ ρ
  apply mul_right_cancel₀ hz
  rw [mul_assoc, hc, inv_mul_cancel₀ hfact, inv_mul_cancel₀ hz]

/-- Independent averages over permutations of two blocks have one inverse centralizer
factor for each block. -/
theorem average_by_partitions {β : Type*} [Fintype β] [DecidableEq β]
    (ψ : (Fintype.card α).Partition → (Fintype.card β).Partition → V) :
    ((((Fintype.card α)! : K) * ((Fintype.card β)! : K))⁻¹) •
        (∑ σ : Equiv.Perm α, ∑ τ : Equiv.Perm β, ψ σ.partition τ.partition) =
      ∑ ρ : (Fintype.card α).Partition, ∑ κ : (Fintype.card β).Partition,
        (((partitionZ ρ : K) * (partitionZ κ : K))⁻¹) • ψ ρ κ := by
  calc
    _ = (((Fintype.card α)! : K)⁻¹) • (∑ σ : Equiv.Perm α,
        (((Fintype.card β)! : K)⁻¹) • ∑ τ : Equiv.Perm β, ψ σ.partition τ.partition) := by
      rw [mul_inv, ← smul_smul, Finset.smul_sum]
    _ = (((Fintype.card α)! : K)⁻¹) • (∑ σ : Equiv.Perm α,
        ∑ κ : (Fintype.card β).Partition, ((partitionZ κ : K)⁻¹) • ψ σ.partition κ) := by
      congr 1
      exact Finset.sum_congr rfl fun σ _ => average_by_partition (ψ σ.partition)
    _ = ∑ ρ : (Fintype.card α).Partition, ((partitionZ ρ : K)⁻¹) •
        ∑ κ : (Fintype.card β).Partition, ((partitionZ κ : K)⁻¹) • ψ ρ κ :=
      average_by_partition (fun ρ => ∑ κ, ((partitionZ κ : K)⁻¹) • ψ ρ κ)
    _ = _ := by simp only [mul_inv, Finset.smul_sum, smul_smul]

end QtSelection.Geometry.Character
