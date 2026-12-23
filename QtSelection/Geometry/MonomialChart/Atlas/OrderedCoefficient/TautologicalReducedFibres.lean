import QtSelection.Geometry.CycleForm.ReducedQuotient
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalDistinctWitness
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalPrincipalReduction

/-!
# Reduced geometric fibres and distinct ordered lifts

On a Ferrers chart a reduced geometric fibre has a characteristic cycle
without repetitions. It admits a distinct ordered lift above that Hilbert
prime. A dense set of such fibres makes the evaluation determinant faithful
and the universal tautological algebra reduced.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "ReducedRing" => reducedOrderedChartRing S D

private abbrev chartGeometricMatrixPoint (p : PrimeSpectrum ChartRing) :
    MatrixPoint (AlgebraicClosure p.asIdeal.ResidueField) (ferrersWords D) := by
  letI : Algebra S (AlgebraicClosure p.asIdeal.ResidueField) :=
    ((geometricResidueMap p).comp (algebraMap S ChartRing)).toAlgebra
  exact pointOfHom (S := S) (chartGeometricResidueHom S D p)

/-- The tautological quotient over the algebraic closure of a Hilbert prime's residue field. -/
abbrev orderedChartGeometricTautologicalRing (p : PrimeSpectrum ChartRing) :=
  Plane (R := AlgebraicClosure p.asIdeal.ResidueField) ⧸
    (chartGeometricMatrixPoint S D p).toOperators.ideal

/-- A reduced geometric tautological fibre gives an ordered lift in the distinct-point open. -/
theorem mem_reducedOrderedChartVandermonde_image_of_reduced_geometricQuotient (hn : 0 < n)
    (p : PrimeSpectrum ChartRing) (hred : IsReduced (orderedChartGeometricTautologicalRing S D p)) :
    p ∈ PrimeSpectrum.comap (algebraMap ChartRing ReducedRing) ''
      (PrimeSpectrum.basicOpen (reducedOrderedChartVandermonde S D hn) : Set (PrimeSpectrum ReducedRing)) := by
  let P := chartGeometricMatrixPoint S D p
  let : IsReduced (Plane (R := AlgebraicClosure p.asIdeal.ResidueField) ⧸ P.toOperators.ideal) := hred
  obtain ⟨C, hcard, hC⟩ := CycleForm.exists_cycle_of_commute P.x P.y P.commute
  change P.cycleForm = CycleForm.cyclePolynomial C at hC
  have hnodup : C.Nodup := CycleForm.nodup_of_formOfAlgebra_planeQuotient_eq_cyclePolynomial
    P.toOperators.ideal P.toOperators.quotientBasis (P.cycleForm_eq_quotient.symm.trans hC)
  exact mem_reducedOrderedChartVandermonde_image_of_geometricCycle_nodup S D hn p C
    (by simpa using hcard) hnodup hC

/-- The set of Hilbert primes with reduced geometric tautological fibre. -/
def orderedChartGeometricallyReducedLocus : Set (PrimeSpectrum ChartRing) :=
  {p | IsReduced (orderedChartGeometricTautologicalRing S D p)}

end QtSelection.Geometry.MonomialChart.Atlas
