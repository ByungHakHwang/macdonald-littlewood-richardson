import QtSelection.Geometry.SpecSmoothLocalization

/-!
# Smooth points of affine schemes over fields
-/

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

universe u

variable {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]

local instance [Algebra.FinitePresentation K R] :
    LocallyOfFinitePresentation (Spec.algebraMap K R) :=
  (LocallyOfFinitePresentation.SpecMap_iff (CommRingCat.ofHom (algebraMap K R))).mpr
    (RingHom.finitePresentation_algebraMap.mpr inferInstance)

/-- Local algebraic smoothness agrees with membership in the scheme's
smooth locus at a prime of an affine algebra over a field. -/
theorem mem_smoothLocus_specAlgebraMap_iff [Algebra.FinitePresentation K R]
    (x : PrimeSpectrum R) :
    x ∈ (Spec.algebraMap K R).smoothLocus ↔ Algebra.IsSmoothAt K x.asIdeal := by
  exact formallySmooth_spec_algebraMap_stalkMap_iff x

/-- The corresponding criterion in an affine open of a scheme over a field. -/
theorem mem_smoothLocus_openAffine_iff [Algebra.FinitePresentation K R]
    {X : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFinitePresentation b]
    (c : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion c]
    (hc : c ≫ b = Spec.algebraMap K R) (x : PrimeSpectrum R) :
    c x ∈ b.smoothLocus ↔ Algebra.IsSmoothAt K x.asIdeal := by
  have h : c x ∈ b.smoothLocus ↔ ((c ≫ b).stalkMap x).hom.FormallySmooth := by
    change x ∈ c ⁻¹ᵁ b.smoothLocus ↔ _
    rw [Scheme.Hom.preimage_smoothLocus_eq c b]
    exact Scheme.Hom.mem_smoothLocus (f := c ≫ b) (x := x)
  rw [hc] at h
  exact h.trans (mem_smoothLocus_specAlgebraMap_iff x)

end QtSelection.Geometry.HamiltonianFlow
