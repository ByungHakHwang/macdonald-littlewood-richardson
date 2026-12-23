import QtSelection.Geometry.MonomialChart.Atlas.PlaneDegeneration
import QtSelection.Geometry.MonomialChart.PlaneParameterOpen

/-!
# Open conditions along polynomial Hilbert families
-/

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable
open QuadraticChart (PlaneVar)

variable {K : Type u} [Field K] {n : ℕ}

theorem familyToFerrers_at_polynomialEvalPrime (hn : 0 < n)
    (G : AffineFamily PlaneVar (Polynomial K) n) (t : K) :
    familyToFerrers (S := K) hn (G.baseChange (Polynomial.evalRingHom t))
        (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K) =
      familyToFerrers (S := K) hn G (polynomialEvalPrime t) := by
  have h := familyToFerrers_natural (S := K) hn G (Polynomial.aeval t)
  change familyToFerrers (S := K) hn (G.baseChange (Polynomial.evalRingHom t)) =
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t)) ≫ familyToFerrers (S := K) hn G at h
  exact congrArg (fun f : Spec (CommRingCat.of K) ⟶ ferrersScheme K hn ↦
    f (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)) h

end QtSelection.Geometry.MonomialChart.Atlas
