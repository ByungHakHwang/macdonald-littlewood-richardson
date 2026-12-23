import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualHigherDirectImage
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalZeroLengthTwo

/-!
# The higher direct image bound in length three

Every residual socle of a length-three plane family is a proper subspace of
its three-dimensional quotient. Two ambient affine opens therefore suffice
to cover each fibre locally over the ordered target.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QtSelection.Geometry.Cohomology AffineFamily
open QuadraticChart (PlaneVar)

universe u

variable (K : Type u) [Field K] [Algebra ℚ K]

set_option backward.isDefEq.respectTransparency false in
/-- The length-three ordered nested projection has no higher structure
direct images in degrees at least two. -/
theorem isZero_orderedNestedFirstToLarge_lengthThree_structureHigherDirectImage (i : ℕ) (hi : 2 ≤ i) :
    IsZero (((Scheme.Modules.pushforward (orderedNestedFirstToLarge K 1)).rightDerived i).obj
      (structureModule _)) := by
  let hn : 0 < 3 := Nat.succ_pos 2
  refine isZero_structureHigherDirectImage_of_affineChartFiberCover
    (orderedNestedFirstToLarge K 1) 2 (fun x ↦ ?_) i hi
  let U := isospectralFerrersOpenCover K hn
  obtain ⟨D, p, hp⟩ := U.exists_eq x
  change FerrersIndex.{u} 3 at D
  let A := reducedOrderedChartRing K D
  let j := isospectralChartInclusion K hn D
  refine ⟨CommRingCat.of A, j, inferInstance, ⟨p, hp⟩, fun q ↦ ?_⟩
  let B := CoordinateRing K (ferrersWords D)
  let : Algebra K A := ((algebraMap B A).comp (algebraMap K B)).toAlgebra
  let f : B →ₐ[K] A := ⟨algebraMap B A, fun _ ↦ rfl⟩
  let G := chartAffineFamily f (by simp : Fintype.card (OrderedLabel.{u} 3) = 3)
  have hClass : familyToFerrers (S := K) hn G = j ≫ isospectralToHilbert K hn := by
    rw [chartAffineFamily_toFerrers, (isospectralChartInclusion_isPullback K hn D).w,
      reducedOrderedChartToChart_eq]
  have hBase : j ≫ isospectralToBase K hn = Spec.algebraMap K A := by
    change j ≫ isospectralToHilbert K hn ≫ hilbertToBase K 3 = _
    rw [← Category.assoc, ← hClass]
    exact familyToFerrers_over_base hn G
  have hG : familyOfAffineHilbertPoint K 3 (j ≫ isospectralToHilbert K hn) = G := by
    apply familyOfAffineHilbertPoint_eq_of_classifying
    exact hClass
  obtain ⟨c, hc⟩ := exists_fixedNestedResidualTarget_of_isospectralAffinePoint K 2 j hBase
  rw [hG] at hc
  let b : Module.Basis (OrderedLabel.{u} 3) A (MvPolynomial PlaneVar A ⧸ G.ideal) :=
    Classical.choose (homEquivChartIdeal f).property
  let L := q.asIdeal.ResidueField
  let G₀ := G.baseChange (algebraMap A L)
  let c₀ (v : PlaneVar) : L := algebraMap A L (c v)
  have hRank : Module.finrank L (residualPointSocle G₀ c₀) < 3 :=
    planeFamily_residualPointSocle_finrank_lt G₀ c₀ (by decide : 1 < 3)
  exact exists_orderedResidualFibreAffineOpenCover_of_finrank_le K A 1 j G c b hc q 2
    (Nat.le_of_lt_succ hRank)

end QtSelection.Geometry.MonomialChart.Atlas
