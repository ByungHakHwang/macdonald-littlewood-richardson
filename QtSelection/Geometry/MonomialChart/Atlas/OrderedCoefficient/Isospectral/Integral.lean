import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.Quotient
import QtSelection.Geometry.MonomialChart.Atlas.GeometricallyIrreducible
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalReducedTestPoint

/-!
# Integrality of the isospectral Hilbert scheme
-/

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable (K : Type u) [Field K] [Algebra ℚ K] {n : ℕ} (hn : 0 < n)

local instance : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective

/-- The lift of the reduced configuration locus is dense in the actual isospectral scheme. -/
theorem isospectralDistinctOpen_dense : Dense (isospectralDistinctOpen K hn : Set (isospectralHilbertScheme K hn)) := by
  let : IrreducibleSpace (ferrersScheme K hn) := ferrersScheme_irreducibleOverField K hn
  obtain ⟨x, hx⟩ := orderedDistinctOpen_nonempty (n := n) K
  let z := (isospectralDistinctIso K hn).inv ⟨x, hx⟩
  have hNonempty : (distinctHilbertImage K hn).Nonempty :=
    ⟨_, ⟨(isospectralDistinctOpen K hn).ι z, z.property, rfl⟩⟩
  rw [isospectralDistinctOpen_eq_preimage_distinctHilbertImage]
  exact ((distinctHilbertImage_isOpen (K := K) (hn := hn)).dense hNonempty).preimage
    (isospectralToHilbert_isOpenMap K hn)

/-- The distinct ordered locus is irreducible via its actual ordered-points isomorphism. -/
theorem isospectralDistinctOpen_isIrreducible :
    IsIrreducible (isospectralDistinctOpen K hn : Set (isospectralHilbertScheme K hn)) := by
  let _ : Nonempty (orderedDistinctOpen K n : Scheme) := by
    obtain ⟨x, hx⟩ := orderedDistinctOpen_nonempty (n := n) K
    exact ⟨⟨x, hx⟩⟩
  let _ : IrreducibleSpace (orderedDistinctOpen K n : Scheme) :=
    (orderedDistinctOpen K n).ι.isOpenEmbedding.irreducibleSpace
  let _ : IrreducibleSpace (isospectralDistinctOpen K hn : Scheme) :=
    (isospectralDistinctIso K hn).hom.homeomorph.irreducibleSpace_iff.mpr inferInstance
  rw [← Scheme.Opens.range_ι, ← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _ (isospectralDistinctOpen K hn).ι.continuous.continuousOn

/-- The actual reduced isospectral Hilbert scheme is integral in positive length. -/
instance isospectralHilbertScheme_isIntegral : IsIntegral (isospectralHilbertScheme K hn) := by
  have hi := (isospectralDistinctOpen_isIrreducible K hn).closure
  rw [(isospectralDistinctOpen_dense K hn).closure_eq] at hi
  let _ : IrreducibleSpace (isospectralHilbertScheme K hn) := (irreducibleSpace_def _).mpr hi
  exact isIntegral_of_irreducibleSpace_of_isReduced _

include hn in
/-- Every reduced ordered Ferrers chart has a domain as its coordinate ring. -/
theorem reducedOrderedChartRing_isDomain (D : FerrersIndex.{u} n) : IsDomain (reducedOrderedChartRing K D) := by
  let x : chart K (ferrersWords D) := Spec.map (CommRingCat.ofHom (ferrersReducedTestPoint K D).toRingHom)
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)
  obtain ⟨y, _⟩ := (reducedOrderedChartToChart_surjective K D hn).surj x
  let _ : Nonempty (Spec (CommRingCat.of (reducedOrderedChartRing K D))) := ⟨y⟩
  exact (affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion (isospectralChartInclusion K hn D))

omit [Algebra ℚ K] in
/-- The length-zero isospectral scheme is also integral over a field. -/
instance isospectralHilbertSchemeZero_isIntegral : IsIntegral (isospectralHilbertSchemeZero K) :=
  IsIntegral.of_isIso (isospectralHilbertSchemeZeroIso K).inv

end QtSelection.Geometry.MonomialChart.Atlas
