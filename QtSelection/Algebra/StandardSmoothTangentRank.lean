import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# Tangent dimensions of standard smooth algebras

A point makes its residue field a module over the algebra. The universal
property of Kähler differentials identifies the tangent space with linear
functionals taking values in that field. A free cotangent basis therefore
gives the tangent dimension at every point.
-/

noncomputable section

namespace QtSelection

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

local notation "Ω" => KaehlerDifferential K R

/-- Values on a cotangent basis determine the derivation at a point. -/
def pointedDerivationsEquiv {ι : Type*} (e : R →ₐ[K] K) (b : Module.Basis ι R Ω) :
    letI : Algebra R K := e.toRingHom.toAlgebra
    (ι → K) ≃ₗ[K] Derivation K R K := by
  letI : Algebra R K := e.toRingHom.toAlgebra
  letI : IsScalarTower K R K :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := R) (A := K)
      (fun c ↦ (e.commutes c).symm)
  let d : (Ω →ₗ[R] K) ≃ₗ[R] Derivation K R K :=
    KaehlerDifferential.linearMapEquivDerivation K R
  exact (b.constr K).trans (d.restrictScalars K)

/-- With finite free cotangent module, the pointwise tangent dimension is
the rank of that module. -/
theorem finrank_pointedDerivations_eq_finrank_kaehlerDifferential (e : R →ₐ[K] K)
    [Module.Free R Ω] [Module.Finite R Ω] :
    letI : Algebra R K := e.toRingHom.toAlgebra
    Module.finrank K (Derivation K R K) = Module.finrank R Ω := by
  let _ : Algebra R K := e.toRingHom.toAlgebra
  let _ : Nontrivial R := e.toRingHom.domain_nontrivial
  let b := Module.Free.chooseBasis R Ω
  rw [← (pointedDerivationsEquiv e b).finrank_eq, Module.finrank_pi,
    Module.finrank_eq_card_basis b]

/-- At a rational point of a standard smooth algebra, the tangent dimension
equals the rank of the free module of Kähler differentials. -/
theorem finrank_pointedDerivations_eq_finrank_kaehlerDifferential_of_isStandardSmooth
    (e : R →ₐ[K] K) [Algebra.IsStandardSmooth K R] :
    letI : Algebra R K := e.toRingHom.toAlgebra
    Module.finrank K (Derivation K R K) = Module.finrank R Ω :=
  finrank_pointedDerivations_eq_finrank_kaehlerDifferential e

end QtSelection
