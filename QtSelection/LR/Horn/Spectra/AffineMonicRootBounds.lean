import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Uniform root bounds under affine specialization

A monic polynomial with multivariate polynomial coefficients keeps its
degree under specialization. Continuous coefficients and Cauchy's root
bound give a uniform bound on all nearby roots.
-/

noncomputable section

open Filter
open scoped Topology NNReal

namespace QtSelection.LR.Horn

variable {σ : Type*}

/-- Evaluation of a monic polynomial family at a fixed scalar is continuous. -/
theorem continuous_eval_monic_affine_specialization
    (p : Polynomial (MvPolynomial σ ℂ)) (hp : p.Monic) (x : ℂ) :
    Continuous (fun y : σ → ℂ ↦ (p.map (MvPolynomial.eval y)).eval x) := by
  simp only [Polynomial.eval_eq_sum_range, hp.natDegree_map, Polynomial.coeff_map]
  exact continuous_finsetSum _ fun i _ ↦ (MvPolynomial.continuous_eval (p.coeff i)).mul continuous_const

/-- The complex roots of a specialized monic polynomial are uniformly
bounded in some neighborhood of any parameter. -/
theorem eventually_bounded_roots_monic_affine_specialization
    (p : Polynomial (MvPolynomial σ ℂ)) (hp : p.Monic) (y₀ : σ → ℂ) :
    ∃ B : ℝ≥0, ∀ᶠ y in 𝓝 y₀, ∀ t, (p.map (MvPolynomial.eval y)).IsRoot t → ‖t‖₊ < B := by
  let b : ℝ≥0 := (Finset.range p.natDegree).sup
    (fun i ↦ ‖MvPolynomial.eval y₀ (p.coeff i)‖₊) + 1
  refine ⟨b + 1, ?_⟩
  have hNear : ∀ᶠ y in 𝓝 y₀, ∀ i ∈ Finset.range p.natDegree,
      ‖MvPolynomial.eval y (p.coeff i)‖₊ < b := by
    rw [Finset.eventually_all]
    intro i hi
    have hlt : ‖MvPolynomial.eval y₀ (p.coeff i)‖₊ < b :=
      (Finset.le_sup (f := fun j ↦ ‖MvPolynomial.eval y₀ (p.coeff j)‖₊) hi).trans_lt
        (lt_add_of_pos_right _ zero_lt_one)
    exact (MvPolynomial.continuous_eval (p.coeff i)).nnnorm.continuousAt.eventually
      (p := fun s ↦ s < b) (Iio_mem_nhds hlt)
  filter_upwards [hNear] with y hy t ht
  have hMonic := hp.map (MvPolynomial.eval y)
  refine (ht.norm_lt_cauchyBound hMonic.ne_zero).trans_le ?_
  rw [Polynomial.cauchyBound, hMonic.leadingCoeff, nnnorm_one, div_one, hp.natDegree_map]
  gcongr
  exact Finset.sup_le fun i hi ↦ by simpa only [Polynomial.coeff_map] using (hy i hi).le

end QtSelection.LR.Horn
