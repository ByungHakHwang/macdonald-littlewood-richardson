import QtSelection.Geometry.Punctual.JordanCentralizer

/-!
# Coordinates of a residual line in a Jordan kernel
-/

namespace QtSelection.Geometry.Punctual

open Matrix

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
variable {s : ι → ℕ}

/-- Only the last position in a Jordan chain can be nonzero in a kernel vector. -/
theorem jordanKernelEntry_eq_zero_of_next {u : JordanCell s → k}
    (hu : jordanShift (K := k) s *ᵥ u = 0)
    (a : JordanCell s) (ha : a.2.val + 1 < s a.1) : u a = 0 := by
  let a' : JordanCell s := ⟨a.1, ⟨a.2.val + 1, ha⟩⟩
  let A : Matrix (JordanCell s) (JordanCell s) k := fun i _ ↦ u i
  have hz : (jordanShift (K := k) s * A) a' a = 0 := by
    change (jordanShift (K := k) s *ᵥ u) a' = 0
    rw [hu, Pi.zero_apply]
  rw [jordanShift_mul_entry] at hz
  have hn : a'.2.val ≠ 0 := Nat.succ_ne_zero _
  have hp : a'.2.val - 1 = a.2.val := Nat.add_sub_cancel _ _
  rw [ite_eq_right hn, hp] at hz
  exact (jordanEntry_inRange s A a a).symm.trans hz

/-- The last position of each nonempty Jordan block. -/
def jordanTerminalCell (hs : ∀ i, 0 < s i) (i : ι) : JordanCell s :=
  ⟨i, ⟨s i - 1, Nat.sub_lt (hs i) (by decide)⟩⟩

/-- A nonterminal entry vanishes. The remaining entry in its block is the
coordinate indexed by that block. -/
theorem jordanKernelEntry_eq_if {u : JordanCell s → k}
    (hs : ∀ i, 0 < s i) (hu : jordanShift (K := k) s *ᵥ u = 0) (a : JordanCell s) :
    u a = if a.2.val + 1 < s a.1 then 0 else u (jordanTerminalCell hs a.1) := by
  by_cases h : a.2.val + 1 < s a.1
  · rw [ite_eq_left h, jordanKernelEntry_eq_zero_of_next hu a h]
  · rw [ite_eq_right h]
    congr 1
    cases a with
    | mk i j =>
      apply congrArg (Sigma.mk i)
      apply Fin.ext
      dsimp [jordanTerminalCell] at h ⊢
      omega

/-- A nonzero kernel vector has a nonzero terminal coordinate. -/
theorem exists_jordanKernelTerminal_ne_zero {u : JordanCell s → k}
    (hs : ∀ i, 0 < s i) (hu : jordanShift (K := k) s *ᵥ u = 0) (h0 : u ≠ 0) :
    ∃ i, u (jordanTerminalCell hs i) ≠ 0 := by
  by_contra! H
  apply h0
  funext a
  rw [jordanKernelEntry_eq_if hs hu a, H, Pi.zero_apply]
  exact ite_self _

end QtSelection.Geometry.Punctual
