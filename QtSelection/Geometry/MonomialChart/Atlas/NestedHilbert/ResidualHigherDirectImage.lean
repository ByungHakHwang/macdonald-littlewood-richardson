import QtSelection.Geometry.Cohomology.ProperLocalAffineCover
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualAffineCoefficientPoint
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualFibreAffineCover
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.AlternantProjCharts

/-!
# Higher direct images of the ordered nested projection

In length at least four, the residual-line cover of each fibre gives the
cohomological bound needed in the derived structure-sheaf comparison.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QtSelection.Geometry.Cohomology
open QuadraticChart (PlaneVar)

variable (K : Type u) [Field K] [Algebra ℚ K]

/-- The proper ordered nested projection in length `k+2` has zero higher
structure direct images in degrees at least `k`, when the length is at
least four. -/
theorem isZero_orderedNestedFirstToLarge_structureHigherDirectImage (k i : ℕ)
    (hk : 3 < (k + 1) + 1) (hi : k ≤ i) :
    IsZero (((Scheme.Modules.pushforward (orderedNestedFirstToLarge K k)).rightDerived i).obj
      (structureModule _)) := by
  let hn : 0 < (k + 1) + 1 := Nat.succ_pos (k + 1)
  refine isZero_structureHigherDirectImage_of_affineChartFiberCover
    (orderedNestedFirstToLarge K k) k (fun x ↦ ?_) i hi
  let U := isospectralFerrersOpenCover K hn
  obtain ⟨D, p, hp⟩ := U.exists_eq x
  change FerrersIndex.{u} ((k + 1) + 1) at D
  let A := reducedOrderedChartRing K D
  let j := isospectralChartInclusion K hn D
  refine ⟨CommRingCat.of A, j, inferInstance, ⟨p, hp⟩, fun q ↦ ?_⟩
  let B := CoordinateRing K (ferrersWords D)
  let : Algebra K A := ((algebraMap B A).comp (algebraMap K B)).toAlgebra
  let f : B →ₐ[K] A := ⟨algebraMap B A, fun _ ↦ rfl⟩
  let G := chartAffineFamily f (by simp : Fintype.card (OrderedLabel.{u} ((k + 1) + 1)) = (k + 1) + 1)
  have hClass : familyToFerrers (S := K) hn G = j ≫ isospectralToHilbert K hn := by
    rw [chartAffineFamily_toFerrers, (isospectralChartInclusion_isPullback K hn D).w,
      reducedOrderedChartToChart_eq]
  have hBase : j ≫ isospectralToBase K hn = Spec.algebraMap K A := by
    change j ≫ isospectralToHilbert K hn ≫ hilbertToBase K ((k + 1) + 1) = _
    rw [← Category.assoc, ← hClass]
    exact familyToFerrers_over_base hn G
  have hG : familyOfAffineHilbertPoint K ((k + 1) + 1) (j ≫ isospectralToHilbert K hn) = G := by
    apply familyOfAffineHilbertPoint_eq_of_classifying
    exact hClass
  obtain ⟨c, hc⟩ := exists_fixedNestedResidualTarget_of_isospectralAffinePoint K (k + 1) j hBase
  rw [hG] at hc
  let b : Module.Basis (OrderedLabel.{u} ((k + 1) + 1)) A (MvPolynomial PlaneVar A ⧸ G.ideal) :=
    Classical.choose (homEquivChartIdeal f).property
  exact exists_orderedResidualFibreAffineOpenCover K A k j G c b hc q hk

end QtSelection.Geometry.MonomialChart.Atlas
