import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Unit specializations in open sets of the parameter line
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart

variable {K : Type*} [Field K]

/-- The prime of the parameter line obtained by evaluating the parameter. -/
def polynomialEvalPrime (t : K) : PrimeSpectrum (Polynomial K) :=
  PrimeSpectrum.comap (Polynomial.evalRingHom t) ⟨⊥, Ideal.isPrime_bot⟩

@[simp]
theorem polynomialEvalPrime_mem_basicOpen (t : K) (f : Polynomial K) :
    polynomialEvalPrime t ∈ PrimeSpectrum.basicOpen f ↔ f.eval t ≠ 0 := by
  rw [PrimeSpectrum.mem_basicOpen, polynomialEvalPrime, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
    Ideal.mem_bot]
  rfl

/-- Every nonempty open of the parameter line meets a unit specialization over an infinite field. -/
theorem exists_unit_polynomialEvalPrime_mem_open [Infinite K]
    {U : Set (PrimeSpectrum (Polynomial K))} (hOpen : IsOpen U) (hU : U.Nonempty) :
    ∃ u : Kˣ, polynomialEvalPrime (u : K) ∈ U := by
  obtain ⟨p, hp⟩ := hU
  obtain ⟨_, ⟨f, rfl⟩, hf, hSub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
    hOpen p hp
  have hfn : f ≠ 0 := by
    intro he
    subst f
    exact ((PrimeSpectrum.mem_basicOpen _ _).mp hf) (Ideal.zero_mem _)
  have hn : Polynomial.X * f ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hfn
  obtain ⟨t, ht⟩ := (Polynomial.eventually_eval_ne_zero_cofinite hn).exists
  rw [Polynomial.eval_mul, Polynomial.eval_X] at ht
  let u := Units.mk0 t (left_ne_zero_of_mul ht)
  exact ⟨u, hSub ((polynomialEvalPrime_mem_basicOpen _ _).mpr (right_ne_zero_of_mul ht))⟩

end QtSelection.Geometry.MonomialChart
