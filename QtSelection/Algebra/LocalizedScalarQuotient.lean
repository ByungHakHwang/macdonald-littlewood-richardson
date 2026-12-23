module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime

/-!
# Localization of a module modulo a scalar multiple
-/

public noncomputable section

namespace QtSelection.Algebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Localizing the module `R` itself produces the regular module over the
localized ring. -/
def localizedSelfLinearEquiv (S : Submonoid R) :
    LocalizedModule S R ≃ₗ[Localization S] Localization S :=
  (LocalizedModule.isBaseChange (S := S) (M := R)).equiv.symm ≪≫ₗ
    (Algebra.TensorProduct.rid R (Localization S) (Localization S)).toLinearEquiv

/-- The prime localization of `R` as a module is its local ring. -/
abbrev localizedAtPrimeSelfLinearEquiv (p : Ideal R) [p.IsPrime] :
    LocalizedModule.AtPrime p R ≃ₗ[Localization.AtPrime p] Localization.AtPrime p :=
  localizedSelfLinearEquiv p.primeCompl

/-- The localization of `M/rM` is the quotient of the localized module by
the image of `r`. -/
def localizedScalarQuotientEquiv (S : Submonoid R) (r : R) :
    LocalizedModule S (QuotSMulTop r M) ≃ₗ[Localization S]
      QuotSMulTop (algebraMap R (Localization S) r) (LocalizedModule S M) :=
  (LocalizedModule.isBaseChange (S := S) (M := QuotSMulTop r M)).equiv.symm ≪≫ₗ
    (QuotSMulTop.algebraMapTensorEquivTensorQuotSMulTop r M (Localization S)).symm ≪≫ₗ
    QuotSMulTop.congr _ (LocalizedModule.isBaseChange (S := S) (M := M)).equiv

/-- The prime localization of `M/rM` is reduction of the localized module
by the scalar in the local ring. -/
abbrev localizedAtPrimeScalarQuotientEquiv (p : Ideal R) [p.IsPrime] (r : R) :
    LocalizedModule.AtPrime p (QuotSMulTop r M) ≃ₗ[Localization.AtPrime p]
      QuotSMulTop (algebraMap R (Localization.AtPrime p) r) (LocalizedModule.AtPrime p M) :=
  localizedScalarQuotientEquiv p.primeCompl r

end QtSelection.Algebra
