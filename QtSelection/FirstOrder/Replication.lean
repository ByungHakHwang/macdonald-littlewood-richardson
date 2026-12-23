import QtSelection.FirstOrder.HookLengths
import QtSelection.Hook.FiniteLeg
import QtSelection.Staircase

/-!
# Replicated hook tables and the staircase sequence

Horizontal replication replaces a hook of arm `a` by the hooks of arms
`n*a, …, n*a+n-1` with the same leg. Grouping their exponents by total hook
length gives the staircase sequence that determines the exponents.
-/

noncomputable section

namespace QtSelection

private def hookInBlock (n e : ℕ) (h : Hook) : Hook := (n * h.1 + e, h.2)

/-- Replicate every arm block in a finitely supported signed hook table. -/
def replicateHookTable (n : ℕ) (β : Hook →₀ ℤ) : Hook →₀ ℤ :=
  ∑ e ∈ Finset.range n, β.mapDomain (hookInBlock n e)

/-- Each of the `n` arms in a replicated block has the original exponent. -/
theorem replicateHookTable_apply_block {n e : ℕ} (he : e < n) (β : Hook →₀ ℤ) (a l : ℕ) :
    replicateHookTable n β (n * a + e, l) = β (a, l) := by
  have hn : 0 < n := Nat.zero_le e |>.trans_lt he
  rw [replicateHookTable, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem e
    (Finset.mem_range.mpr he)]
  · have hInj : Function.Injective (hookInBlock n e) := by
      intro x y h
      have hArm := congrArg Prod.fst h
      have hLeg := congrArg Prod.snd h
      apply Prod.ext
      · simpa only [hookInBlock, Nat.mul_add_div hn, Nat.div_eq_of_lt he, Nat.add_zero] using
          congrArg (· / n) hArm
      · exact hLeg
    exact Finsupp.mapDomain_apply_of_injective hInj β (a, l)
  · intro e' he' hne
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨h, hh⟩
    have hArm := congrArg Prod.fst hh
    have hMod := congrArg (· % n) hArm
    exact hne (by simpa [hookInBlock, Nat.mod_eq_of_lt (Finset.mem_range.mp he'),
      Nat.mod_eq_of_lt he] using hMod)

/-- The stretched hook-length exponent is the staircase coefficient of the
original bounded-leg table. -/
theorem hookLengthExponents_replicateHookTable {n : ℕ} (β : (ℕ × Fin n) →₀ ℤ) (r : ℕ) :
    FirstOrder.hookLengthExponents (replicateHookTable n (β.embDomain (finiteLegHook n))) r =
      stretchedPhi β r := by
  classical
  rw [FirstOrder.hookLengthExponents, replicateHookTable, Finsupp.mapDomain_finsetSum,
    Finsupp.finsetSum_apply, stretchedPhi_eq_sum_offsets]
  simp_rw [← Finsupp.mapDomain_fun_comp, Finsupp.mapDomain_apply, Finsupp.sum,
    Finsupp.support_embDomain, Finset.sum_map, Finsupp.embDomain_apply_self]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro e _
  change (Finsupp.single (n * h.1 + e + (h.2 : ℕ) + 1) (β h)) r = _
  rw [Finsupp.single_apply]
  by_cases hR : n * h.1 + (h.2 : ℕ) + e + 1 = r
  · rw [ite_eq_left hR, ite_eq_left (by omega)]
  · rw [ite_eq_right hR, ite_eq_right (by omega)]

end QtSelection
