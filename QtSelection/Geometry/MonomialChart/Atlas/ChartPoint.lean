import QtSelection.Geometry.MonomialChart.Atlas.AffinePoint
import QtSelection.Geometry.MonomialChart.Representable.AffineFamily

/-!
# Compatibility of universal chart families with the Hilbert classifying map
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R] {n : ℕ}

/-- The family of an arbitrary algebra-valued chart point has the prescribed
classifying morphism into the glued scheme. -/
theorem chartAffineFamily_toFerrers (hn : 0 < n) (D : FerrersIndex.{u} n)
    (f : CoordinateRing S (ferrersWords D) →ₐ[S] R) :
    familyToFerrers hn (chartAffineFamily f (by simp)) =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ferrersChartInclusion S hn D := by
  let F := chartAffineFamily f (by simp : Fintype.card (ULift.{u} (Fin n)) = n)
  let h : HasMonomialBasis (ferrersWords D) F.ideal := (homEquivChartIdeal f).property
  change familyToFerrers hn F = _
  rw [familyToFerrers_of_basis hn F D h]
  apply pointInGlued_eq_of_ideal_eq
  exact basisChartPoint_ideal F D h

/-- The chart family over a quotient of the coefficients is the base change
of the chart family. -/
theorem chartAffineFamily_coefficientQuotient (K : Type u) [Field K] {n : ℕ}
    (D : FerrersIndex.{u} n) (R : Type u) [CommRing R] [Algebra K R]
    [Algebra (CoordinateRing K (ferrersWords D)) R]
    [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
    (hn : 0 < n) (J : Ideal R) :
    (chartAffineFamily (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords D)) (R ⧸ J))
      (by simp) : AffineFamily QuadraticChart.PlaneVar (R ⧸ J) n) =
      (chartAffineFamily (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords D)) R)
        (by simp) : AffineFamily QuadraticChart.PlaneVar R n).baseChange (Ideal.Quotient.mk J) := by
  let q : R →ₐ[K] R ⧸ J := IsScalarTower.toAlgHom K R (R ⧸ J)
  obtain ⟨i, hi⟩ := ferrersWords_hasOne hn D
  exact chartAffineFamily_comp q (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords D)) R) (by simp) hi

end QtSelection.Geometry.MonomialChart.Atlas
