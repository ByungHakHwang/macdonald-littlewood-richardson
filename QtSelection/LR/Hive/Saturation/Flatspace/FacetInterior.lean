import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.LinearCombination

/-!
# Relative interior points of affine facets

If removing one constraint enlarges a finite planar system of affine
inequalities, and the original system has a strictly feasible point, the
removed constraint has a relative interior point avoiding any finite set.
-/

namespace QtSelection.LR.Hive.Saturation

/-- One affine function in a planar system of inequalities. -/
def affineConstraint {ι : Type*} (a b c : ι → ℝ) (j : ι) (x : ℝ × ℝ) : ℝ :=
  a j * x.1 + b j * x.2 + c j

private theorem affineConstraint_combo {ι : Type*} (a b c : ι → ℝ) (j : ι)
    (p q : ℝ × ℝ) {r t : ℝ} (hrt : r + t = 1) :
    affineConstraint a b c j (r • p + t • q) =
      r * affineConstraint a b c j p + t * affineConstraint a b c j q := by
  change a j * (r * p.1 + t * q.1) + b j * (r * p.2 + t * q.2) + c j =
    r * (a j * p.1 + b j * p.2 + c j) + t * (a j * q.1 + b j * q.2 + c j)
  linear_combination -c j * hrt

private theorem exists_strict_facet_point {ι : Type*} (s : Finset ι)
    {i : ι} (hi : i ∈ s) (a b c : ι → ℝ) (p q : ℝ × ℝ)
    (hp : ∀ j ∈ s, affineConstraint a b c j p < 0)
    (hq : ∀ j ∈ s, j ≠ i → affineConstraint a b c j q ≤ 0)
    (hv : 0 < affineConstraint a b c i q) :
    ∃ x : ℝ × ℝ, affineConstraint a b c i x = 0 ∧
      ∀ j ∈ s, j ≠ i → affineConstraint a b c j x < 0 := by
  let gp := affineConstraint a b c i p
  let gq := affineConstraint a b c i q
  have hgp : gp < 0 := hp i hi
  have hgq : 0 < gq := hv
  have hD : 0 < gq - gp := sub_pos.mpr (hgp.trans hgq)
  let r := gq / (gq - gp)
  let t := -gp / (gq - gp)
  have hr : 0 < r := div_pos hgq hD
  have ht : 0 < t := div_pos (neg_pos.mpr hgp) hD
  have hrt : r + t = 1 := by
    dsimp [r, t]
    rw [← add_div, ← sub_eq_add_neg, div_self hD.ne']
  refine ⟨r • p + t • q, ?_, ?_⟩
  · rw [affineConstraint_combo a b c i p q hrt]
    change r * gp + t * gq = 0
    dsimp [r, t]
    field_simp
    ring
  · intro j hj hjne
    rw [affineConstraint_combo a b c j p q hrt]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hr (hp j hj))
      (mul_nonpos_of_nonneg_of_nonpos ht.le (hq j hj hjne))

/-- An essential constraint of a strictly feasible finite planar system
has a point on its line where all other constraints are strict, and the
point can be chosen outside any prescribed finite set. -/
theorem exists_facet_point_avoiding_finite {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {i : ι} (hi : i ∈ s) (a b c : ι → ℝ) (p q : ℝ × ℝ)
    (hp : ∀ j ∈ s, affineConstraint a b c j p < 0)
    (hq : ∀ j ∈ s, j ≠ i → affineConstraint a b c j q ≤ 0)
    (hv : 0 < affineConstraint a b c i q) {F : Set (ℝ × ℝ)} (hF : F.Finite) :
    ∃ x ∉ F, affineConstraint a b c i x = 0 ∧
      ∀ j ∈ s, j ≠ i → affineConstraint a b c j x < 0 := by
  obtain ⟨x, hxi, hx⟩ := exists_strict_facet_point s hi a b c p q hp hq hv
  let line : ℝ → ℝ × ℝ := fun t => (x.1 + t * b i, x.2 - t * a i)
  have hLineEq (t : ℝ) : affineConstraint a b c i (line t) = 0 := by
    rw [← hxi]
    simp only [affineConstraint, line]
    ring
  have hLineZero : line 0 = x := by simp [line]
  have hInject : Function.Injective line := by
    intro t t' he
    by_cases hb : b i = 0
    · have ha : a i ≠ 0 := by
        intro ha
        have hp₀ := hp i hi
        simp only [affineConstraint, ha, hb, zero_mul, zero_add] at hp₀ hv
        exact (not_lt_of_ge hp₀.le) hv
      have hy := congrArg Prod.snd he
      change x.2 - t * a i = x.2 - t' * a i at hy
      have hh : t * a i = t' * a i := by linarith only [hy]
      exact mul_right_cancel₀ ha hh
    · have hy := congrArg Prod.fst he
      change x.1 + t * b i = x.1 + t' * b i at hy
      exact mul_right_cancel₀ hb (add_left_cancel hy)
  let T : Set ℝ := ⋂ j ∈ s.erase i, {t | affineConstraint a b c j (line t) < 0}
  have hOpen : IsOpen T := by
    apply isOpen_biInter_finset
    intro j _
    apply isOpen_lt ?_ continuous_const
    simp only [affineConstraint, line]
    fun_prop
  have hZero : 0 ∈ T := by
    simp only [T, Set.mem_iInter, Set.mem_ofPred_eq, hLineZero]
    intro j hj
    exact hx j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpen 0 hZero
  have hInfinite : (Metric.ball (0 : ℝ) ε).Infinite := by
    rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite (by linarith)
  obtain ⟨t, ht, htF⟩ := hInfinite.exists_notMem_finite (hF.preimage hInject.injOn)
  refine ⟨line t, htF, hLineEq t, ?_⟩
  intro j hj hji
  exact Set.mem_iInter.mp (Set.mem_iInter.mp (hBall ht) j) (Finset.mem_erase.mpr ⟨hji, hj⟩)

end QtSelection.LR.Hive.Saturation
