import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.Integral
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedTripleLowerDimension
import QtSelection.Geometry.Punctual.IntegralOpenDimension

/-!
# Integrality and dimension of ordered charts over characteristic-zero fields
-/

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] {n : ℕ} (hn : 0 < n)

/-- Every actual reduced ordered Ferrers chart over a characteristic-zero
field is a domain. -/
theorem reducedOrderedChartRing_isDomain_overField (h : 0 < n) (D : FerrersIndex.{u} n) :
    IsDomain (reducedOrderedChartRing K D) :=
  reducedOrderedChartRing_isDomain K h D

/-- The actual isospectral Hilbert scheme has dimension twice its length over
any characteristic-zero field. -/
theorem isospectralHilbertScheme_topologicalKrullDim
    (k : Type u) [Field k] [Algebra ℚ k] {r : ℕ} (hr : 0 < r) :
    topologicalKrullDim (isospectralHilbertScheme k hr) = (2 * r : ℕ) := by
  let e := isospectralDistinctIso k hr
  obtain ⟨x, hx⟩ := orderedDistinctOpen_nonempty (n := r) k
  let : Nonempty (isospectralDistinctOpen k hr : Scheme) := ⟨e.inv ⟨x, hx⟩⟩
  exact (Punctual.topologicalKrullDim_eq_of_isOpenImmersion k
    (isospectralToBase k hr) (isospectralDistinctOpen k hr).ι).symm.trans
      ((e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans
        (orderedDistinctOpen_topologicalKrullDim k r))

/-- The single-factor dimension formula with the canonical rational algebra. -/
theorem isospectralHilbertScheme_topologicalKrullDim_overField :
    topologicalKrullDim (isospectralHilbertScheme K hn) = (2 * n : ℕ) :=
  isospectralHilbertScheme_topologicalKrullDim K hn

include hn in
/-- Every actual reduced ordered Ferrers chart has dimension twice its
length over any characteristic-zero field. -/
theorem reducedOrderedChartRing_ringKrullDim_overField (D : FerrersIndex.{u} n) :
    ringKrullDim (reducedOrderedChartRing K D) = (2 * n : ℕ) := by
  let : IsDomain (reducedOrderedChartRing K D) := reducedOrderedChartRing_isDomain_overField K hn D
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm.trans
    ((Punctual.topologicalKrullDim_spec_eq_of_isOpenImmersion K (isospectralToBase K hn)
      (isospectralChartInclusion K hn D)).trans
      (isospectralHilbertScheme_topologicalKrullDim_overField K hn))

end

end QtSelection.Geometry.MonomialChart.Atlas
