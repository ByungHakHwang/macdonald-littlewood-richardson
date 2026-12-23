import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalDistinctOpenImage
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalInvariantReduction
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalReducedTestPoint

/-!
# Haiman's label identification over an integral plane Hilbert scheme
-/

open AlgebraicGeometry

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart Representable

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable {n : ℕ} (D : FerrersIndex.{u} n)

local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Taut" => Plane (R := Chart) ⧸ orderedChartTautologicalIdeal K D
local notation "Reduced" => reducedOrderedChartRing K D

omit [IsAlgClosed K] in
/-- All Ferrers chart rings of an integral plane Hilbert scheme are domains. -/
theorem ferrersChart_isDomain_of_isIntegral (hn : 0 < n) [IsIntegral (ferrersScheme K hn)] :
    IsDomain Chart := by
  let x : PrimeSpectrum K := ⟨⊥, Ideal.isPrime_bot⟩
  let f := ferrersReducedTestPoint K D
  let : Nonempty (Spec (CommRingCat.of Chart)) := ⟨PrimeSpectrum.comap f.toRingHom x⟩
  exact (affine_isIntegral_iff (CommRingCat.of Chart)).mp
    (isIntegral_of_isOpenImmersion (ferrersChartInclusion K hn D))

/-- The trace discriminant open is dense on each domain Ferrers chart. -/
theorem orderedChartTautologicalDiscriminant_dense_of_domain [IsDomain Chart] (hn : 0 < n) :
    Dense (PrimeSpectrum.basicOpen (orderedChartTautologicalDiscriminant K D) :
      Set (PrimeSpectrum Chart)) :=
  (reducedOrderedChartVandermonde_faithful_iff_dense_discriminant K D hn).mp
    (reducedOrderedChartVandermonde_faithful_of_domain_grid K D hn)

/-- The tautological finite free algebra on a Ferrers chart of an integral
Hilbert scheme is reduced. -/
theorem orderedChartTautological_isReduced_of_isIntegral (hn : 0 < n)
    [IsIntegral (ferrersScheme K hn)] : IsReduced Taut := by
  let : IsDomain Chart := ferrersChart_isDomain_of_isIntegral K D hn
  exact orderedChartTautological_isReduced_of_dense_discriminant K D
    (orderedChartTautologicalDiscriminant_dense_of_domain K D hn)

/-- On an integral Hilbert scheme the actual labelled tautological map
identifies the tautological chart algebra with the label stabilizer invariants. -/
def reducedOrderedChartLabelEquivStabilizer_of_isIntegral (hn : 0 < n)
    [IsIntegral (ferrersScheme K hn)] (i : OrderedLabel.{u} n) :
    Taut ≃ₐ[Chart] reducedOrderedChartStabilizerSubalgebra K D i :=
  let _ : IsReduced Taut := orderedChartTautological_isReduced_of_isIntegral K D hn
  reducedOrderedChartLabelEquivStabilizer_of_reduced K D hn i

/-- Over an integral Hilbert scheme the labelled evaluation on any affine
base change has the actual specialized tautological ideal as kernel. -/
theorem orderedChartFiberLabelEval_ker_of_isIntegral (hn : 0 < n)
    [IsIntegral (ferrersScheme K hn)]
    (T : Type u) [CommRing T] [Algebra K T] [Algebra Chart T] [IsScalarTower K Chart T]
    (i : OrderedLabel.{u} n) :
    RingHom.ker (orderedChartFiberLabelEval K D T i).toRingHom =
      (homEquivChartIdeal (IsScalarTower.toAlgHom K Chart T)).val := by
  let : IsReduced Taut := orderedChartTautological_isReduced_of_isIntegral K D hn
  exact orderedChartFiberLabelEval_ker_of_reduced K D T hn i

/-- Integral Hilbert schemes have a unique scalar expression for alternating
elements on every Ferrers chart. -/
theorem reducedOrderedChart_isSign_iff_existsUnique_of_isIntegral (hn : 0 < n)
    [IsIntegral (ferrersScheme K hn)] (x : Reduced) :
    (∀ σ : Equiv.Perm (OrderedLabel.{u} n),
      reducedOrderedChartRelabel K D σ x = Equiv.Perm.sign σ • x) ↔
    ∃! r : Chart, x = r • reducedOrderedChartVandermonde K D hn := by
  let : IsDomain Chart := ferrersChart_isDomain_of_isIntegral K D hn
  have hV := reducedOrderedChartVandermonde_faithful_of_domain_grid K D hn
  constructor
  · intro hx
    obtain ⟨r, hr⟩ := (reducedOrderedChart_isSign_iff_rat K D hn x).mp hx
    exact ⟨r, hr, fun s hs ↦ hV (hs.symm.trans hr)⟩
  · rintro ⟨r, hr, _⟩
    exact (reducedOrderedChart_isSign_iff_rat K D hn x).mpr ⟨r, hr⟩

end QtSelection.Geometry.MonomialChart.Atlas
