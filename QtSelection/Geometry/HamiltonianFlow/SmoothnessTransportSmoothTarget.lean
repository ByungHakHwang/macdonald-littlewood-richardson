import QtSelection.Geometry.HamiltonianFlow.SmoothnessTransportAlgebra
import QtSelection.Geometry.HamiltonianFlow.SmoothnessTransportDerivation

/-!
# Tangent dimension at a smooth rational point

The derivations at a smooth rational point identify with coordinate
directions on an étale polynomial chart. Their number equals the local
Krull dimension of the point.
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

universe u

private def atPrimeAwayEquivOfComap {A : Type u} [CommRing A] (s : A)
    (q : Ideal (Localization.Away s)) [q.IsPrime] (p : Ideal A) [p.IsPrime]
    (h : q.comap (algebraMap A (Localization.Away s)) = p) :
    Localization.AtPrime p ≃ₐ[A] Localization.AtPrime q := by
  subst p
  exact IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers s) q

/-- A smooth rational point on a finitely presented algebra has a
derivation space of dimension equal to its local Krull dimension. -/
theorem exists_derivationEquiv_at_smooth_rational
    {K A : Type u} [Field K] [CommRing A] [Algebra K A] [Algebra.FinitePresentation K A]
    (e : A →ₐ[K] K) :
    letI : Algebra A K := e.toAlgebra
    letI : (RingHom.ker e.toRingHom).IsPrime := RingHom.ker_isPrime e.toRingHom
    Algebra.IsSmoothAt K (RingHom.ker e.toRingHom) →
    ∃ d : ℕ, Nonempty (Derivation K A K ≃ₗ[K] (Fin d → K)) ∧
      ringKrullDim (Localization.AtPrime (RingHom.ker e.toRingHom)) = (d : WithBot ℕ∞) := by
  intro hSmooth
  let : Algebra A K := e.toAlgebra
  let : IsScalarTower K A K := IsScalarTower.of_algebraMap_eq fun k ↦ (e.commutes k).symm
  let p := RingHom.ker e.toRingHom
  let : p.IsPrime := RingHom.ker_isPrime e.toRingHom
  obtain ⟨s, hs, hStd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth K p
  let C := Localization.Away s
  have hUnit : IsUnit (e s) := isUnit_iff_ne_zero.mpr hs
  let e' : C →ₐ[K] K := IsLocalization.Away.liftAlgHom s hUnit
  have he' (a : A) : e' (algebraMap A C a) = e a :=
    IsLocalization.Away.lift_eq (S := C) (g := e.toRingHom) s hUnit a
  let : Algebra C K := e'.toAlgebra
  let : IsScalarTower K C K := IsScalarTower.of_algebraMap_eq fun k ↦ (e'.commutes k).symm
  let : IsScalarTower A C K := IsScalarTower.of_algebraMap_eq fun a ↦ (he' a).symm
  let : Algebra.FormallyEtale A C :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := C) (Submonoid.powers s)
  obtain ⟨ι, τ, hτ, hι, ⟨P⟩⟩ := hStd.out
  let : Finite τ := hτ
  let : Finite ι := hι
  let d := P.dimension
  let : Algebra.IsStandardSmoothOfRelativeDimension d K C :=
    P.isStandardSmoothOfRelativeDimension rfl
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial d K C
  let R := MvPolynomial (Fin d) K
  let : Algebra R C := g.toAlgebra
  let : IsScalarTower K R C := IsScalarTower.of_algebraMap_eq fun k ↦ (g.commutes k).symm
  let : Algebra.Etale R C := RingHom.etale_algebraMap.mp hg
  let : Algebra R K := (e'.comp g).toAlgebra
  let : IsScalarTower R C K := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower K R K := IsScalarTower.of_algebraMap_eq fun k ↦ ((e'.comp g).commutes k).symm
  let u : Derivation K C K ≃ₗ[K] Derivation K A K :=
    (derivationCompAlgebraMapEquiv (R := K) (A := A) (B := C) (M := K)).restrictScalars K
  let v : Derivation K C K ≃ₗ[K] Derivation K R K :=
    (derivationCompAlgebraMapEquiv (R := K) (A := R) (B := C) (M := K)).restrictScalars K
  let q := RingHom.ker e'.toRingHom
  let : q.IsPrime := RingHom.ker_isPrime e'.toRingHom
  have hp : q.comap (algebraMap A C) = p := by
    ext z
    change e' (algebraMap A C z) = 0 ↔ e z = 0
    rw [he']
  let equivalence := atPrimeAwayEquivOfComap s q p hp
  exact ⟨d, ⟨u.symm.trans (v.trans (MvPolynomial.mkDerivationEquiv K).symm)⟩,
    equivalence.toRingEquiv.ringKrullDim.trans
      (ringKrullDim_at_rational_of_standardSmoothDimension e')⟩

end QtSelection.Geometry.HamiltonianFlow
