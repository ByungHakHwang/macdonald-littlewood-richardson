import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Marked labels in assigned column blocks

The selected indices in a column are exactly the marked labels assigned to
that column. Each such subset can be placed first in an ordering of the
marked alphabet.
-/

namespace QtSelection.Geometry.Column

universe u v

variable {σ : Type u} {ι : Type v} {m : ℕ} {h : ι → ℕ}
variable (assign : σ → ι) (label : Fin m ↪ σ)
variable (block : ∀ j, Fin (h j) ≃ {i : σ // assign i = j})

/-- The marked indices in the specified column block. -/
noncomputable def marks (j : ι) : Finset (Fin (h j)) := by
  classical
  exact Finset.univ.filter (fun a ↦ (block j a).val ∈ Set.range label)

@[simp]
theorem mem_marks (j : ι) (a : Fin (h j)) :
    a ∈ marks assign label block j ↔ (block j a).val ∈ Set.range label := by
  classical
  simp [marks]

private noncomputable def markedIndex (j : ι) (i : {i : Fin m // assign (label i) = j}) :
    ↥(marks assign label block j) :=
  ⟨(block j).symm ⟨label i.val, i.property⟩,
    (mem_marks assign label block j _).mpr (by simp)⟩

/-- Marks on a block are precisely the labels that were assigned to that block. -/
noncomputable def marksEquiv (j : ι) :
    ↥(marks assign label block j) ≃ {i : Fin m // assign (label i) = j} := by
  classical
  refine (Equiv.ofBijective (markedIndex assign label block j) ⟨?_, ?_⟩).symm
  · intro a b hab
    apply Subtype.ext
    apply label.injective
    have hv := congrArg Subtype.val hab
    have hh := congrArg (fun k ↦ (block j k).val) hv
    simpa [markedIndex] using hh
  · intro a
    obtain ⟨i, hi⟩ := (mem_marks assign label block j a.val).mp a.property
    have hji : assign (label i) = j := hi ▸ (block j a.val).property
    refine ⟨⟨i, hji⟩, Subtype.ext ?_⟩
    apply (block j).injective
    change (block j) ((block j).symm ⟨label i, hji⟩) = block j a.val
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext hi

/-- The equivalence between marks agrees with the original global labels. -/
@[simp]
theorem label_marksEquiv (j : ι) (a : ↥(marks assign label block j)) :
    label (marksEquiv assign label block j a).val = (block j a.val).val := by
  have he := (marksEquiv assign label block j).symm_apply_apply a
  change markedIndex assign label block j (marksEquiv assign label block j a) = a at he
  have hv := congrArg Subtype.val he
  have hh := congrArg (fun k ↦ (block j k).val) hv
  simpa [markedIndex] using hh

/-- An ordering of the selected block extends to an ordering of all marked
labels that places the selected block first. -/
theorem exists_markOrder (j : ι)
    (e : Fin (marks assign label block j).card ≃ ↥(marks assign label block j)) :
    ∃ (r : ℕ) (order : Fin ((marks assign label block j).card + r) ≃ Fin m),
      ∀ a : Fin (marks assign label block j).card,
        label (order (a.castAdd r)) = (block j (e a).val).val := by
  classical
  let p (i : Fin m) := assign (label i) = j
  let r := Fintype.card {i : Fin m // ¬p i}
  let other : Fin r ≃ {i : Fin m // ¬p i} := (Fintype.equivFin _).symm
  let first : Fin (marks assign label block j).card ≃ {i : Fin m // p i} :=
    e.trans (marksEquiv assign label block j)
  let order := finSumFinEquiv.symm.trans ((first.sumCongr other).trans (Equiv.sumCompl p))
  refine ⟨r, order, fun a ↦ ?_⟩
  change label (((first.sumCongr other).trans (Equiv.sumCompl p))
    (finSumFinEquiv.symm (a.castAdd r))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  exact label_marksEquiv assign label block j (e a)

/-- The product over marked labels groups into constant factors, one for each
column, with exponent equal to the number of selected labels in that column. -/
theorem prod_assign_label_eq [Fintype ι] {M : Type*} [CommMonoid M] (f : ι → M) :
    (∏ i : Fin m, f (assign (label i))) =
      ∏ j : ι, f j ^ (marks assign label block j).card := by
  classical
  rw [← Fintype.prod_fiberwise' (fun i : Fin m ↦ assign (label i)) f]
  apply Finset.prod_congr rfl
  intro j _
  rw [Finset.prod_const, Finset.card_univ, ← Fintype.card_congr (marksEquiv assign label block j),
      Fintype.card_coe]

end QtSelection.Geometry.Column
