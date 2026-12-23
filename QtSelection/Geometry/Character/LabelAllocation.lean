import Mathlib.GroupTheory.Perm.Sign

/-!
# The permutation action on two-block allocations

An allocation is the subset of labels assigned to the first factor. Its
stabilizer acts by independent permutations of the two blocks, with the
sign equal to the product of the two restricted signs.
-/

noncomputable section

namespace QtSelection.Geometry.Character

/-- The allocations of `k` labels to the first of two blocks. -/
abbrev LabelAllocation (α : Type*) (k : ℕ) := {s : Finset α // s.card = k}

variable {α : Type*} {k : ℕ}

private def labelAllocationPerm (g : Equiv.Perm α) : Equiv.Perm (LabelAllocation α k) :=
  g.finsetCongr.subtypeEquiv fun s ↦ by simp

/-- Relabelling permutes the allocations by mapping the first block's subset. -/
def labelAllocationAction (k : ℕ) : Equiv.Perm α →* Equiv.Perm (LabelAllocation α k) where
  toFun := labelAllocationPerm
  map_one' := Equiv.ext fun s ↦ Subtype.ext s.val.map_refl
  map_mul' g h := Equiv.ext fun s ↦ Subtype.ext (s.val.map_map h.toEmbedding g.toEmbedding).symm

@[simp]
theorem labelAllocationAction_apply_val (g : Equiv.Perm α) (s : LabelAllocation α k) :
    (labelAllocationAction k g s).val = s.val.map g.toEmbedding := rfl

/-- Members of a fixed allocation are preserved under the label permutation. -/
theorem labelAllocation_stabilizer_mem_iff (g : Equiv.Perm α) (s : LabelAllocation α k)
    (hg : labelAllocationAction k g s = s) (x : α) : g x ∈ s.val ↔ x ∈ s.val := by
  have he := congrArg Subtype.val hg
  rw [labelAllocationAction_apply_val] at he
  nth_rw 1 [← he]
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]

variable [DecidableEq α]

/-- The restriction of an allocation stabilizer to the first block. -/
def labelAllocationFirstPerm (g : Equiv.Perm α) (s : LabelAllocation α k)
    (hg : labelAllocationAction k g s = s) : Equiv.Perm {x // x ∈ s.val} :=
  g.subtypePerm (labelAllocation_stabilizer_mem_iff g s hg)

/-- The restriction of an allocation stabilizer to the second block. -/
def labelAllocationSecondPerm (g : Equiv.Perm α) (s : LabelAllocation α k)
    (hg : labelAllocationAction k g s = s) : Equiv.Perm {x // x ∉ s.val} :=
  g.subtypePerm (fun x ↦ not_congr (labelAllocation_stabilizer_mem_iff g s hg x))

/-- The sign of a stabilizing permutation is multiplicative over the two blocks. -/
theorem labelAllocation_stabilizer_sign [Fintype α] (g : Equiv.Perm α) (s : LabelAllocation α k)
    (hg : labelAllocationAction k g s = s) :
    Equiv.Perm.sign g = Equiv.Perm.sign (labelAllocationFirstPerm g s hg) *
      Equiv.Perm.sign (labelAllocationSecondPerm g s hg) := by
  let e := Equiv.Set.sumCompl (s.val : Set α)
  let g' := Equiv.Perm.sumCongr (labelAllocationFirstPerm g s hg) (labelAllocationSecondPerm g s hg)
  have he : ∀ x, e (g' x) = g (e x) := by
    intro x
    cases x <;> rfl
  rw [← Equiv.Perm.sign_eq_sign_of_equiv g' g e he, Equiv.Perm.sign_sumCongr]

end QtSelection.Geometry.Character
