import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic

/-!
# Separation of a finite collection by a linear coordinate

A product of the nonzero linear polynomials attached to the unwanted
equalities gives a single polynomial whose nonvanishing separates a point
from the rest of its finite fiber.
-/

noncomputable section

namespace QtSelection.LR.Horn

/-- One linear coordinate separates a point from every distinct point in a finite set. -/
theorem exists_linear_coordinate_separating_finite_fiber {σ : Type*} [Fintype σ]
    (S : Set (σ → ℂ)) (hS : S.Finite) (x : σ → ℂ) :
    ∃ c : σ → ℂ, ∀ z ∈ S, (∑ i, c i * z i) = (∑ i, c i * x i) → z = x := by
  classical
  let T := hS.toFinset.erase x
  let L (z : σ → ℂ) : MvPolynomial σ ℂ :=
    ∑ i, MvPolynomial.C (z i - x i) * MvPolynomial.X i
  have hEval (z c : σ → ℂ) : MvPolynomial.eval c (L z) = ∑ i, (z i - x i) * c i := by
    simp only [L, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hNonzero (z : σ → ℂ) (hz : z ∈ T) : L z ≠ 0 := by
    have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ x i := by
      by_contra! h
      exact hzx (funext h)
    intro h
    let d : σ → ℂ := Pi.single i 1
    have hOne := hEval z d
    rw [h, map_zero] at hOne
    have hSum : (∑ j, (z j - x j) * d j) = z i - x i := by
      simp [d, Pi.single_apply, mul_ite]
    exact hi (sub_eq_zero.mp (hOne.trans hSum).symm)
  let P := ∏ z ∈ T, L z
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hNonzero
  obtain ⟨c, hc⟩ : ∃ c : σ → ℂ, MvPolynomial.eval c P ≠ 0 := by
    by_contra! h
    exact hP (MvPolynomial.funext fun c ↦ (h c).trans (map_zero _).symm)
  refine ⟨c, fun z hz he ↦ ?_⟩
  by_contra hzx
  have hzT : z ∈ T := Finset.mem_erase.mpr ⟨hzx, hS.mem_toFinset.mpr hz⟩
  have hL : MvPolynomial.eval c (L z) = 0 := by
    rw [hEval]
    simp_rw [sub_mul, mul_comm _ (c _)]
    rw [Finset.sum_sub_distrib, he, sub_self]
  apply hc
  change MvPolynomial.eval c (∏ z ∈ T, L z) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero hzT hL

end QtSelection.LR.Horn
