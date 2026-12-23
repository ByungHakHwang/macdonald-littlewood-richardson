import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ReducedChart

/-!
# The scalars of the reduced ordered chart
-/

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing S D

/-- The reduced ordered chart still surjects onto its Hilbert chart on scheme points. -/
theorem reducedOrderedChartToChart_surjective (hn : 0 < n) : Surjective (reducedOrderedChartToChart S D) :=
  MorphismProperty.of_isPullback (P := @Surjective)
    (reducedOrderedChartInclusion_isPullback S hn D) inferInstance

/-- Exactly the nilpotent Hilbert-chart scalars vanish on the reduced ordered chart. -/
theorem algebraMap_reducedOrderedChartRing_ker (hn : 0 < n) :
    RingHom.ker (algebraMap Chart Reduced) = nilradical Chart := by
  let _ : IsReduced Reduced :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  have hs := reducedOrderedChartToChart_surjective S D hn
  rw [reducedOrderedChartToChart_eq] at hs
  apply le_antisymm
  · intro x hx
    apply nilpotent_iff_mem_prime.mpr
    intro J hJ
    obtain ⟨p, hp⟩ := hs.surj (⟨J, hJ⟩ : PrimeSpectrum Chart)
    change PrimeSpectrum.comap (algebraMap Chart Reduced) p = (⟨J, hJ⟩ : PrimeSpectrum Chart) at hp
    have hI := congrArg PrimeSpectrum.asIdeal hp
    change (PrimeSpectrum.comap (algebraMap Chart Reduced) p).asIdeal = J at hI
    rw [← hI]
    change algebraMap Chart Reduced x ∈ p.asIdeal
    rw [RingHom.mem_ker.mp hx]
    exact p.asIdeal.zero_mem
  · intro x hx
    exact RingHom.mem_ker.mpr ((mem_nilradical.mp hx).map (algebraMap Chart Reduced)).eq_zero

/-- On a reduced Hilbert chart the scalar inclusion into the ordered chart is injective. -/
theorem algebraMap_reducedOrderedChartRing_injective [IsReduced (CoordinateRing S (ferrersWords D))]
    (hn : 0 < n) : Function.Injective (algebraMap Chart Reduced) := by
  rw [RingHom.injective_iff_ker_eq_bot, algebraMap_reducedOrderedChartRing_ker S D hn, nilradical_eq_bot_iff]
  infer_instance

end QtSelection.Geometry.MonomialChart.Atlas
