import QtSelection.Algebra.GradedLocalFreeness
import QtSelection.Algebra.HomogeneousLocalProjectiveDimension
import QtSelection.Algebra.HomogeneousPolynomialGrading

/-!
# Homogeneous local freeness for polynomial algebras
-/

noncomputable section

open DirectSum MvPolynomial

namespace QtSelection.Algebra

variable {R ι : Type*} [CommRing R] [IsLocalRing R]

local notation "P" => MvPolynomial ι R
local notation "Q" => polynomialHomogeneousMaximalIdeal R ι
local notation "S" => Ideal.primeCompl Q
local notation "Pₘ" => Localization.AtPrime Q
local notation "gradeP" => polynomialHomogeneousGrade R ι

/-- Every denominator outside the homogeneous maximal ideal has a unit
constant component in the polynomial ring itself. -/
theorem polynomialHomogeneousPrimeCompl_gradeZero_isUnit (s : S) :
    IsUnit (decompose gradeP (s : P) 0 : P) :=
  polynomialHomogeneousGrade_decompose_zero_isUnit R ι
    (IsLocalRing.notMem_maximalIdeal.mp (show constantCoeff (s : P) ∉ IsLocalRing.maximalIdeal R from s.2))

variable {M : Type*} [AddCommGroup M] [Module (MvPolynomial ι R) M]
  [Module.Finite (MvPolynomial ι R) M]
variable (moduleGrade : ℕ → AddSubmonoid M) [Decomposition moduleGrade]
  [SetLike.GradedSMul (polynomialHomogeneousGrade R ι) moduleGrade]
variable [Module.Projective (Localization.AtPrime (polynomialHomogeneousMaximalIdeal R ι))
  (LocalizedModule (polynomialHomogeneousMaximalIdeal R ι).primeCompl M)]

/-- Projectivity at the homogeneous maximal ideal gives a homogeneous free
basis. Its shifts respect any lower bound on the degrees of the module. -/
theorem exists_shiftedFreeEquiv_of_polynomialHomogeneous_projective (d₀ : ℕ)
    (hBound : ∀ d < d₀, moduleGrade d = ⊥) :
    ∃ (k : ℕ) (shift : Fin k → ℕ) (e : (Fin k → P) ≃ₗ[P] M),
      (∀ i, d₀ ≤ shift i) ∧ ∀ d x, x ∈ shiftedFreeGrade gradeP shift d ↔ e x ∈ moduleGrade d :=
  exists_shiftedFreeEquiv_of_localized_projective (T := Pₘ) S
    (LocalizedModule.mkLinearMap S M) gradeP moduleGrade
    polynomialHomogeneousPrimeCompl_gradeZero_isUnit d₀ hBound

end QtSelection.Algebra
