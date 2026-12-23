import QtSelection.Geometry.Column.SplittingCurvilinearRank
import QtSelection.Geometry.MonomialChart.Atlas.PlaneIntegral
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalIntegral
import QtSelection.Geometry.Punctual.SmoothStalkDepth
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-!
# Rank of a flat isospectral projection
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open QtSelection.Geometry.Column Representable

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] {n : ℕ} (hn : 0 < n)

/-- Once the finite isospectral Hilbert projection is flat, its rank is
`n!` throughout the Hilbert scheme. The rank can be read on a single
curvilinear chart, since the Hilbert scheme is irreducible. -/
theorem isospectralToHilbert_finrank_of_flat [Flat (isospectralToHilbert K hn)]
    (y : ferrersScheme K hn) : (isospectralToHilbert K hn).finrank y = n.factorial := by
  let p := isospectralToHilbert K hn
  let D : FerrersIndex.{u} n := curvilinearColumnIndex n
  let C := CoordinateRing K (ferrersWords D)
  let A := reducedOrderedChartRing K D
  let : IsLocallyNoetherian (ferrersScheme K hn) :=
    LocallyOfFiniteType.isLocallyNoetherian (ferrersToBase K hn)
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let : IsDomain C := ferrersChart_isDomain_of_isIntegral K D hn
  let x : PrimeSpectrum C := ⟨⊥, Ideal.isPrime_bot⟩
  let : Module.Free C A := curvilinearReducedChart_free K hn
  let : Module.Finite C A := reducedOrderedChartRing_finite K D hn
  have hx : (reducedOrderedChartToChart K D).finrank x = n.factorial := by
    rw [reducedOrderedChartToChart_eq, Scheme.Hom.finrank_SpecMap_algebraMap]
    exact curvilinearReducedChart_rankAtStalk K hn x
  calc
    p.finrank y = p.finrank (ferrersChartInclusion K hn D x) :=
      p.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace y _
    _ = (reducedOrderedChartToChart K D).finrank x :=
      (Scheme.Hom.finrank_of_isPullback _ _ _ _ (isospectralChartInclusion_isPullback K hn D) x).symm
    _ = n.factorial := hx

omit [IsAlgClosed K] in
/-- Flatness of the finite isospectral projection also gives the depth
equality at every stalk of the isospectral Hilbert scheme. -/
theorem isospectralScheme_depth_eq_ringKrullDim_of_flat
    [Flat (isospectralToHilbert K hn)] (x : isospectralHilbertScheme K hn) :
    (IsLocalRing.depth (ModuleCat.of ((isospectralHilbertScheme K hn).presheaf.stalk x)
      ((isospectralHilbertScheme K hn).presheaf.stalk x)) : WithBot ℕ∞) =
      ringKrullDim ((isospectralHilbertScheme K hn).presheaf.stalk x) := by
  let π := ferrersToBase K hn
  let p := isospectralToHilbert K hn
  let : IsLocallyNoetherian (ferrersScheme K hn) := LocallyOfFiniteType.isLocallyNoetherian π
  let : IsLocallyNoetherian (isospectralHilbertScheme K hn) := LocallyOfFiniteType.isLocallyNoetherian p
  exact QtSelection.Geometry.stalk_depth_eq_ringKrullDim_of_flat_locallyQuasiFinite p x
    (QtSelection.Geometry.stalk_depth_eq_ringKrullDim_of_smooth π (p x))

end QtSelection.Geometry.MonomialChart.Atlas
