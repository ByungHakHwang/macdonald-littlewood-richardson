import QtSelection.Geometry.Character.SignAverage

/-!
# Sign written in terms of all cycle lengths

The permutation partition includes one part for each fixed point.
-/

namespace QtSelection.Geometry.Character

theorem sign_eq_prod_partition_parts {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) :
    Equiv.Perm.sign p = (p.partition.parts.map fun r => (-1 : ℤˣ) ^ (r - 1)).prod := by
  rw [Equiv.Perm.parts_partition, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate]
  simp only [Nat.sub_self, pow_zero, Multiset.prod_replicate, one_pow, mul_one]
  rw [Equiv.Perm.sign_of_cycleType']
  congr 1
  apply Multiset.map_congr rfl
  intro r hr
  cases r with
  | zero => exact (Nat.not_succ_le_zero 1 (Equiv.Perm.two_le_of_mem_cycleType hr)).elim
  | succ r => simp [pow_succ]

/-- The sign in the coefficient field is the product of the signs of the individual cycles. -/
theorem permutationSign_eq_prod_parts {k G α : Type*} [Field k] [Group G] [Fintype α] [DecidableEq α]
    (p : G →* Equiv.Perm α) (g : G) :
    (↑(permutationSign (k := k) p g) : k) =
      ((p g).partition.parts.map fun r => (-1 : k) ^ (r - 1)).prod := by
  let castSign : ℤˣ →* k := (Units.coeHom k).comp (Units.map (Int.castRingHom k).toMonoidHom)
  have hneg : castSign (-1) = (-1 : k) := by simp [castSign]
  change castSign (Equiv.Perm.sign (p g)) = _
  rw [sign_eq_prod_partition_parts, map_multiset_prod, Multiset.map_map]
  simp [hneg]

end QtSelection.Geometry.Character
