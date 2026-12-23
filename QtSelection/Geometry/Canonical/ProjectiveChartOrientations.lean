import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Orientations of coordinate frames on projective charts
-/

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open Equiv

variable {m : ℕ}

/-- Swapping the omitted coordinates identifies their two complements. -/
def projectiveChartSwap (i j : Fin (m + 1)) :
    {x : Fin (m + 1) // x ≠ i} ≃ {x : Fin (m + 1) // x ≠ j} :=
  (swap i j).subtypeEquiv fun x ↦ by
    simpa only [swap_apply_left] using ((swap i j).injective.ne_iff (x := x) (y := i)).symm

@[simp]
theorem projectiveChartSwap_apply_val (i j : Fin (m + 1))
    (x : {x : Fin (m + 1) // x ≠ i}) :
    (projectiveChartSwap i j x).val = swap i j x.val :=
  rfl

@[simp]
theorem projectiveChartSwap_symm_apply_val (i j : Fin (m + 1))
    (y : {y : Fin (m + 1) // y ≠ j}) :
    ((projectiveChartSwap i j).symm y).val = swap i j y.val :=
  rfl

/-- The frame of chart `i` is obtained from the increasing frame of chart
zero by swapping zero with `i`. -/
def projectiveChartFrame (i : Fin (m + 1)) : Fin m ≃ {x : Fin (m + 1) // x ≠ i} :=
  (finSuccAboveEquiv 0).trans (projectiveChartSwap 0 i)

@[simp]
theorem projectiveChartFrame_apply_val (i : Fin (m + 1)) (k : Fin m) :
    (projectiveChartFrame i k).val = swap 0 i k.succ := by
  simp [projectiveChartFrame, finSuccAboveEquiv_apply]

/-- The swap of omitted coordinates expressed in the two chart frames. -/
def projectiveChartTransitionPerm (i j : Fin (m + 1)) : Perm (Fin m) :=
  ((projectiveChartFrame i).trans (projectiveChartSwap i j)).trans (projectiveChartFrame j).symm

@[simp]
theorem projectiveChartFrame_transition (i j : Fin (m + 1)) (k : Fin m) :
    projectiveChartFrame j (projectiveChartTransitionPerm i j k) =
      projectiveChartSwap i j (projectiveChartFrame i k) := by
  simp [projectiveChartTransitionPerm]

/-- The transition permutation has the two frame signs and the sign of one
swap of distinct ambient coordinates. -/
theorem sign_projectiveChartTransitionPerm {i j : Fin (m + 1)} (hij : i ≠ j) :
    Perm.sign (projectiveChartTransitionPerm i j) =
      -(Perm.sign (swap 0 i) * Perm.sign (swap 0 j)) := by
  let g : Perm (Fin (m + 1)) := ((swap 0 i).trans (swap i j)).trans (swap 0 j)
  have hg₀ : g 0 = 0 := by simp [g]
  have hg (x : Fin (m + 1)) : g x ≠ 0 ↔ x ≠ 0 := by
    simpa only [hg₀] using (g.injective.ne_iff (x := x) (y := (0 : Fin (m + 1))))
  let e := finSuccAboveEquiv (0 : Fin (m + 1))
  have hperm : projectiveChartTransitionPerm i j = e.symm.permCongr (g.subtypePerm hg) := by
    apply Equiv.ext
    intro k
    apply e.injective
    apply Subtype.ext
    change (e ((projectiveChartFrame j).symm (projectiveChartSwap i j (projectiveChartFrame i k)))).val =
      (e (e.symm ((g.subtypePerm hg) (e k)))).val
    rw [Equiv.apply_symm_apply]
    have hpoint (x : {x : Fin (m + 1) // x ≠ j}) :
        e ((projectiveChartFrame j).symm x) = (projectiveChartSwap 0 j).symm x := by
      change e (e.symm ((projectiveChartSwap 0 j).symm x)) = _
      exact Equiv.apply_symm_apply e _
    rw [hpoint]
    rfl
  rw [hperm, Perm.sign_permCongr, Perm.sign_subtypePerm]
  · simp only [g, Perm.sign_trans, Perm.sign_swap hij, neg_one_mul, mul_neg]
    rw [mul_comm]
  · intro x hx hx₀
    subst x
    exact hx hg₀

end QtSelection.Geometry.Canonical.ProjectiveSpace
