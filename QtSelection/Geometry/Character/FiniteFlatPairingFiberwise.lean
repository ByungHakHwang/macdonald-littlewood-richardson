import QtSelection.Geometry.Character.PerfectPairingFiberwise
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.LocalRing.Module

/-!
# Fibrewise perfectness of a finite flat algebra's multiplication pairing

Duals of finitely presented modules commute with localization. Therefore
local perfectness of the product pairing can be tested at maximal ideals.
Over an algebraically closed base, rational fibres suffice for a finite
flat algebra on an affine scheme of finite type.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Column

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

section Localization

variable [Module.FinitePresentation R A]

private abbrev pairingLocalizedInclusion (p : Ideal R) [p.IsPrime] :
    A →ₗ[R] (Localization.AtPrime p ⊗[R] A) :=
  TensorProduct.mk R (Localization.AtPrime p) A 1

private def pairingLocalizedDual (p : Ideal R) [p.IsPrime] :
    Module.Dual R A →ₗ[R]
      Module.Dual (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] A) :=
  IsLocalizedModule.mapExtendScalars p.primeCompl (pairingLocalizedInclusion p)
    (Algebra.linearMap R (Localization.AtPrime p)) (Localization.AtPrime p)

private instance pairingLocalizedDual_isLocalizedModule (p : Ideal R) [p.IsPrime] :
    IsLocalizedModule p.primeCompl (pairingLocalizedDual (R := R) (A := A) p) :=
  Module.FinitePresentation.isLocalizedModule_mapExtendScalars _ _ _ _

omit [Module.FinitePresentation R A] in
private theorem pairingLocalizedDual_product (p : Ideal R) [p.IsPrime]
    (τ : A →ₗ[R] R) (x : A) :
    pairingLocalizedDual p (splittingProductPairing τ x) =
      splittingProductPairing (Module.Dual.baseChange (Localization.AtPrime p) τ)
        (pairingLocalizedInclusion p x) := by
  let S := Localization.AtPrime p
  apply (TensorProduct.isBaseChange R A S).algHom_ext
  intro y
  change pairingLocalizedDual p (splittingProductPairing τ x) (pairingLocalizedInclusion p y) = _
  have hMap (f : A →ₗ[R] R) :
      pairingLocalizedDual p f (pairingLocalizedInclusion p y) = algebraMap R S (f y) := by
    change IsLocalizedModule.map p.primeCompl (pairingLocalizedInclusion p) (Algebra.linearMap R S)
      f (pairingLocalizedInclusion p y) = _
    exact IsLocalizedModule.map_apply _ _ _ _ _
  rw [hMap, splittingProductPairing_apply, splittingProductPairing_apply]
  change algebraMap R S (τ (x * y)) = Module.Dual.baseChange S τ ((1 : S) ⊗ₜ[R] x * (1 : S) ⊗ₜ[R] y)
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, Module.Dual.baseChange_apply_tmul,
    Algebra.smul_def]

/-- A finitely presented algebra has a perfect product pairing if the
localized pairings at all maximal ideals are perfect. -/
theorem splittingProductPairing_bijective_of_maximalLocalization (τ : A →ₗ[R] R)
    (h : ∀ (p : Ideal R) [p.IsMaximal],
      Function.Bijective
        (splittingProductPairing (Module.Dual.baseChange (Localization.AtPrime p) τ))) :
    Function.Bijective (splittingProductPairing τ) := by
  refine bijective_of_isLocalized_maximal
    (fun p _ ↦ Localization.AtPrime p ⊗[R] A) (fun p _ ↦ pairingLocalizedInclusion p)
    (fun p _ ↦ Module.Dual (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] A))
    (fun p _ ↦ pairingLocalizedDual p) (splittingProductPairing τ) ?_
  intro p hp
  let S := Localization.AtPrime p
  have hMap : IsLocalizedModule.map p.primeCompl (pairingLocalizedInclusion p) (pairingLocalizedDual p)
      (splittingProductPairing τ) =
      (splittingProductPairing (Module.Dual.baseChange S τ)).restrictScalars R := by
    apply IsLocalizedModule.linearMap_ext p.primeCompl (pairingLocalizedInclusion p) (pairingLocalizedDual p)
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, IsLocalizedModule.map_apply, LinearMap.comp_apply]
    exact pairingLocalizedDual_product p τ x
  rw [hMap]
  exact h p

end Localization

/-- A finite flat algebra over a finite-type algebra of an algebraically
closed field has a perfect product pairing if all rational fibres do. -/
theorem splittingProductPairing_bijective_of_rationalPoints_of_finite_flat
    {K : Type*} [Field K] [IsAlgClosed K] [Algebra K R] [Algebra.FiniteType K R]
    [Module.Finite R A] [Module.Flat R A] (τ : A →ₗ[R] R)
    (h : ∀ f : R →ₐ[K] K, letI := f.toRingHom.toAlgebra
      Function.Bijective (splittingProductPairing (Module.Dual.baseChange K τ))) :
    Function.Bijective (splittingProductPairing τ) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  let : Module.FinitePresentation R A := Module.finitePresentation_of_finite R A
  apply splittingProductPairing_bijective_of_maximalLocalization τ
  intro p hp
  let : Field (R ⧸ p) := Ideal.Quotient.field p
  let : Module.Finite K (R ⧸ p) := finite_of_finite_type_of_isJacobsonRing K (R ⧸ p)
  let e : K ≃ₐ[K] R ⧸ p := AlgEquiv.ofBijective (Algebra.ofId K (R ⧸ p))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let f : R →ₐ[K] K := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K p)
  have hKer : RingHom.ker f.toRingHom = p := by
    change RingHom.ker (e.symm.toRingHom.comp (Ideal.Quotient.mk p)) = p
    rw [RingHom.ker_comp_of_injective _ e.symm.injective, Ideal.mk_ker]
  let p' := RingHom.ker f.toRingHom
  let : p'.IsPrime := RingHom.ker_isPrime f.toRingHom
  let S := Localization.AtPrime p'
  let : Module.Flat S (S ⊗[R] A) := Module.Flat.baseChange R S A
  have hFree : Module.Free S (S ⊗[R] A) := Module.free_of_flat_of_isLocalRing
  have hLocal := splittingProductPairing_bijective_atPrime_of_point_of_free f.toRingHom τ hFree (h f)
  have transfer {q r : Ideal R} [q.IsPrime] [r.IsPrime] (hEq : q = r)
      (hq : Function.Bijective (splittingProductPairing (Module.Dual.baseChange (Localization.AtPrime q) τ))) :
      Function.Bijective (splittingProductPairing (Module.Dual.baseChange (Localization.AtPrime r) τ)) := by
    subst r
    exact hq
  exact transfer hKer hLocal

end QtSelection.Geometry.Character
