import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smooth points of affine schemes

The stalk map of the structure morphism on an affine scheme tests smoothness
of the corresponding prime localization over the original base.
-/

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry

universe u

variable {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]

/-- The structure morphism is formally smooth on its stalk map at a prime
exactly when the algebra is smooth at that prime. -/
theorem formallySmooth_spec_algebraMap_stalkMap_iff (x : PrimeSpectrum A) :
    ((Spec.algebraMap K A).stalkMap x).hom.FormallySmooth ↔
      Algebra.IsSmoothAt K x.asIdeal := by
  let φ := CommRingCat.ofHom (algebraMap K A)
  let p := (x.comap φ.hom).asIdeal
  let q := x.asIdeal
  let : q.LiesOver p := ⟨rfl⟩
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver p q
  let : Algebra.FormallyEtale K (Localization.AtPrime p) :=
    Algebra.FormallyEtale.of_isLocalization p.primeCompl
  trans Algebra.FormallySmooth (Localization.AtPrime p) (Localization.AtPrime q)
  · rw [← RingHom.formallySmooth_algebraMap]
    exact RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff (Scheme.arrowStalkMapSpecIso φ x)
  · exact (Algebra.FormallySmooth.iff_restrictScalars (R := K)).symm

/-- The affine structure morphism is locally of finite type exactly when
the section algebra is of finite type. -/
theorem locallyOfFiniteType_spec_algebraMap_iff :
    LocallyOfFiniteType (Spec.algebraMap K A) ↔ Algebra.FiniteType K A :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).trans RingHom.finiteType_algebraMap

end QtSelection.Geometry
