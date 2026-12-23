import QtSelection.Algebra.EtaleTangent
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Pointed tangent equivalence of affine open immersions
-/

noncomputable section

open AlgebraicGeometry

namespace QtSelection.Geometry

universe u

variable {K R T : Type u} [CommRing K] [CommRing R] [CommRing T] [Algebra K R] [Algebra K T]

/-- At a point factoring through an open affine immersion, restriction
gives the same space of derivations along the two affine presentations. -/
def pointedDerivationEquivOfSpecOpen (f : R →ₐ[K] T) (e : T →ₐ[K] K)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom f.toRingHom))] :
    letI : Algebra T K := e.toRingHom.toAlgebra
    letI : Algebra R K := (e.comp f).toRingHom.toAlgebra
    Derivation K T K ≃ₗ[K] Derivation K R K := by
  let _ : Algebra T K := e.toRingHom.toAlgebra
  let _ : Algebra R K := (e.comp f).toRingHom.toAlgebra
  let _ : Algebra R T := f.toRingHom.toAlgebra
  let _ : IsScalarTower K R T := IsScalarTower.of_algebraMap_eq (fun k ↦ (f.commutes k).symm)
  let _ : IsScalarTower K T K := IsScalarTower.of_algebraMap_eq (fun k ↦ (e.commutes k).symm)
  let _ : IsScalarTower K R K :=
    IsScalarTower.of_algebraMap_eq (fun k ↦ ((e.comp f).commutes k).symm)
  let _ : IsScalarTower R T K := IsScalarTower.of_algebraMap_eq' rfl
  have hEtale : f.toRingHom.Etale :=
    (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale.{u})
      (φ := CommRingCat.ofHom (R := R) (S := T) f.toRingHom)).mp inferInstance
  let _ : Algebra.Etale R T := RingHom.etale_algebraMap.mp hEtale
  exact pointedDerivationEquivOfFormallyEtale K R T

/-- In particular, tangent dimension is invariant under passing to an
affine open chart containing the same point. -/
theorem finrank_pointedDerivation_eq_of_specOpen (f : R →ₐ[K] T) (e : T →ₐ[K] K)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom f.toRingHom))] :
    letI : Algebra T K := e.toRingHom.toAlgebra
    letI : Algebra R K := (e.comp f).toRingHom.toAlgebra
    Module.finrank K (Derivation K T K) = Module.finrank K (Derivation K R K) :=
  (pointedDerivationEquivOfSpecOpen f e).finrank_eq

end QtSelection.Geometry
