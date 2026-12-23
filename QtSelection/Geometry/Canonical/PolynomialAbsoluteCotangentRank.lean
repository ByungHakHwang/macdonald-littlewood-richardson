import QtSelection.Geometry.Canonical.KaehlerTransitivity
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.Dimension

/-!
# Cotangent rank of the polynomial charts of the projective ambient
-/

noncomputable section

open KaehlerDifferential
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "A" => MvPolynomial ι R
set_option hygiene true

variable (K R : Type u) [CommRing K] [CommRing R] [Nontrivial R] [Algebra K R]
  [Module.Free R Ω[R⁄K]] [Module.Finite R Ω[R⁄K]] (ι : Type*) [Fintype ι]

omit [Nontrivial R] [Module.Free R Ω[R⁄K]] [Module.Finite R Ω[R⁄K]] [Fintype ι] in
/-- The chosen polynomial variables split off the relative differentials
from the cotangent module over the original coefficient ring. -/
def polynomialAbsoluteCotangentSplit :
    Ω[A⁄K] ≃ₗ[A] (A ⊗[R] Ω[R⁄K]) × Ω[A⁄R] := by
  let b := KaehlerDifferential.mvPolynomialBasis R ι
  let d := fun i : ι ↦ D K A (MvPolynomial.X i)
  apply kaehlerTransitivitySplit K R A b d
  intro i
  simp [d, b]

/-- Adding polynomial coordinates adds their number to the cotangent
rank over the original base. -/
theorem finrank_polynomialAbsoluteCotangent :
    Module.finrank A Ω[A⁄K] = Module.finrank R Ω[R⁄K] + Fintype.card ι := by
  let b := KaehlerDifferential.mvPolynomialBasis R ι
  let : Module.Free A Ω[A⁄R] := Module.Free.of_basis b
  let : Module.Finite A Ω[A⁄R] := Module.Finite.of_basis b
  rw [(polynomialAbsoluteCotangentSplit K R ι).finrank_eq, Module.finrank_prod,
    Module.finrank_baseChange, Module.finrank_eq_card_basis b]

/-- Localizing a formally étale map preserves the polynomial chart's
absolute cotangent rank. -/
theorem finrank_polynomialAbsoluteCotangent_atPrime (p : Ideal A) [p.IsPrime] :
    Module.finrank (Localization.AtPrime p) Ω[Localization.AtPrime p⁄K] =
      Module.finrank R Ω[R⁄K] + Fintype.card ι := by
  let T := Localization.AtPrime p
  let : Algebra.FormallyEtale A T := Algebra.FormallyEtale.of_isLocalization p.primeCompl
  let : Module.Free A Ω[A⁄R] := Module.Free.of_basis (KaehlerDifferential.mvPolynomialBasis R ι)
  let : Module.Free A Ω[A⁄K] := Module.Free.of_equiv (polynomialAbsoluteCotangentSplit K R ι).symm
  rw [← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A T).finrank_eq,
    Module.finrank_baseChange]
  exact finrank_polynomialAbsoluteCotangent K R ι

end QtSelection.Geometry.Canonical

section LocalizedCoefficients

namespace QtSelection.Geometry.Canonical

open MonomialChart.Atlas

universe u

variable (K A : Type u) [Field K] [CharZero K] [CommRing A] [IsDomain A]
  [Algebra K A] [Algebra.Smooth K A] (p : Ideal A) [p.IsPrime]

/-- Localizing a smooth integral finite-type algebra at a prime preserves
its absolute cotangent dimension. -/
theorem finrank_cotangent_atPrime_of_smoothDomain {d : ℕ} (h : ringKrullDim A = d) :
    Module.finrank (Localization.AtPrime p) (KaehlerDifferential K (Localization.AtPrime p)) = d := by
  let T := Localization.AtPrime p
  let : Module.Flat A (KaehlerDifferential K A) := Module.Flat.of_projective
  let : Algebra.FormallyEtale A T := Algebra.FormallyEtale.of_isLocalization p.primeCompl
  let q : PrimeSpectrum A := ⟨p, ‹p.IsPrime›⟩
  have hRank := rankAtStalk_kaehler_eq_ringKrullDim_of_smoothDomain K A q
  rw [h] at hRank
  rw [← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A T).finrank_eq,
    ← Module.rankAtStalk_eq_finrank_tensorProduct (M := KaehlerDifferential K A) q]
  exact_mod_cast hRank

end QtSelection.Geometry.Canonical

end LocalizedCoefficients
