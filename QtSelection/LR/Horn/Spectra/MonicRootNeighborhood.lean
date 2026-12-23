import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Nearby roots of a monic polynomial family

Factorization over the complex numbers bounds the value at a point below
by the corresponding power of its distance to the closest root. This gives
local persistence of at least one root near any fixed root of the base
polynomial.
-/

noncomputable section

open Filter
open scoped Topology

namespace QtSelection.LR.Horn

private theorem pow_card_le_norm_prod_sub (r : Multiset ℂ) (x : ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ z ∈ r, ε ≤ ‖x - z‖) :
    ε ^ r.card ≤ ‖(r.map (x - ·)).prod‖ := by
  induction r using Multiset.induction_on with
  | empty => simp
  | cons z r ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, Complex.norm_mul]
    exact mul_le_mul (h z (Multiset.mem_cons_self _ _))
      (ih fun y hy ↦ h y (Multiset.mem_cons_of_mem hy))
      (pow_nonneg hε _) (norm_nonneg _)

/-- A sufficiently small value of a monic polynomial at a point forces a nearby root. -/
theorem exists_root_dist_lt_of_norm_eval_lt_pow (p : Polynomial ℂ) (hm : p.Monic)
    (x : ℂ) (ε : ℝ) (hε : 0 ≤ ε) (h : ‖p.eval x‖ < ε ^ p.natDegree) :
    ∃ z, p.IsRoot z ∧ dist z x < ε := by
  by_contra! hNone
  have hRoots (z : ℂ) (hz : z ∈ p.roots) : ε ≤ ‖x - z‖ := by
    have hb := hNone z ((Polynomial.mem_roots hm.ne_zero).mp hz)
    rwa [dist_comm, dist_eq_norm] at hb
  have hs : p.Splits := IsAlgClosed.splits p
  have hb := pow_card_le_norm_prod_sub p.roots x ε hε hRoots
  rw [← hs.natDegree_eq_card_roots, ← hs.eval_eq_prod_roots_of_monic hm] at hb
  exact (not_lt_of_ge hb) h

/-- The roots of a fixed-degree monic family meet every neighborhood of
a root of the base polynomial, eventually in the parameter. -/
theorem eventually_exists_root_dist_lt_of_continuousAt_eval {Y : Type*} [TopologicalSpace Y]
    (p : Y → Polynomial ℂ) (y₀ : Y) (x₀ : ℂ) (d : ℕ)
    (hm : ∀ᶠ y in 𝓝 y₀, (p y).Monic) (hd : ∀ᶠ y in 𝓝 y₀, (p y).natDegree = d)
    (hRoot : (p y₀).IsRoot x₀) (hCont : ContinuousAt (fun y ↦ (p y).eval x₀) y₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 y₀, ∃ z, (p y).IsRoot z ∧ dist z x₀ < ε := by
  have hSmall : ∀ᶠ y in 𝓝 y₀, ‖(p y).eval x₀‖ < ε ^ d := by
    have hOpen : Set.Iio (ε ^ d) ∈ 𝓝 ‖(p y₀).eval x₀‖ := by
      apply Iio_mem_nhds
      rw [show (p y₀).eval x₀ = 0 from hRoot, norm_zero]
      exact pow_pos hε _
    exact hCont.norm.eventually (p := fun a ↦ a < ε ^ d) hOpen
  filter_upwards [hm, hd, hSmall] with y hym hyd hys
  apply exists_root_dist_lt_of_norm_eval_lt_pow (p y) hym x₀ ε hε.le
  rwa [hyd]

end QtSelection.LR.Horn
