import QtSelection.Geometry.Column.AxisSwapAlternation
import QtSelection.Geometry.Column.SplittingCurvilinearPerfectPairing
import QtSelection.Geometry.Column.SplittingCurvilinearRowRank
import QtSelection.Geometry.Column.SplittingPairingTransport

/-!
# Perfect Haiman alternation on the curvilinear row chart

The coefficient and ordered algebras identify with those on the column chart by axis exchange.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Column

open MonomialChart MonomialChart.Atlas MonomialChart.Representable

universe u

private abbrev rowIndexAt (_ : Type u) (n : ℕ) : FerrersIndex.{u} n := curvilinearRowIndex n
private abbrev columnIndexAt (_ : Type u) (n : ℕ) : FerrersIndex.{u} n := curvilinearColumnIndex n

variable (S : Type u) [CommRing S] [IsDomain S] {n : ℕ} (hn : 0 < n)

local notation "Dᵣ" => rowIndexAt S n
local notation "Dcol" => columnIndexAt S n
local notation "Cᵣ" => CoordinateRing S (ferrersWords Dᵣ)
local notation "Ccol" => CoordinateRing S (ferrersWords Dcol)
local notation "Aᵣ" => reducedOrderedChartRing S Dᵣ
local notation "Taut" => QuadraticChart.Plane (R := Cᵣ) ⧸ orderedChartTautologicalIdeal S Dᵣ

/-- The determinant has faithful scalar multiplication on the curvilinear row chart. -/
theorem curvilinearRowReducedChart_vandermonde_faithful :
    Function.Injective (fun r : Cᵣ ↦ r • reducedOrderedChartVandermonde S Dᵣ hn) :=
  ferrersTransposeReducedChart_vandermonde_faithful S Dcol hn
    (curvilinearReducedChart_vandermonde_faithful S hn)

/-- The actual descended determinant functional has a perfect multiplication pairing on the row chart. -/
theorem curvilinearRowReducedChart_alternate_pairing_bijective (a : Aᵣ →ₗ[Cᵣ] Cᵣ)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom S Dᵣ hn).toLinearMap = orderedChartAlternate S Dᵣ) :
    Function.Bijective (splittingProductPairing a) := by
  obtain ⟨b, hb, _⟩ := curvilinearReducedChart_alternate_descends S hn
  let ε := Equiv.Perm.sign (ferrersTransposeBasisEquiv Dcol).symm
  let v : Ccol := ε • (1 : Ccol)
  have hv : IsUnit v := by
    change IsUnit (ε • (1 : Ccol))
    rw [Units.smul_def, zsmul_eq_mul, mul_one]
    exact ε.isUnit.map (Int.castRingHom Ccol)
  have hT (x : Aᵣ) : (curvilinearRowToColumnChartAlgEquiv S n).toRingEquiv (a x) =
      (v • b) (ferrersTransposeReducedChartEquiv S Dcol x) := by
    change ferrersTransposeChartAlgEquiv S Dcol (a x) = v * b (ferrersTransposeReducedChartEquiv S Dcol x)
    rw [ferrersTransposeReducedChart_alternate S Dcol hn
      (curvilinearReducedChart_vandermonde_faithful S hn) a b ha hb]
    change ε • b (ferrersTransposeReducedChartEquiv S Dcol x) =
      (ε • (1 : Ccol)) * b (ferrersTransposeReducedChartEquiv S Dcol x)
    simp only [Units.smul_def, zsmul_eq_mul, mul_one]
  exact splittingProductPairing_bijective_of_ringEquiv (curvilinearRowToColumnChartAlgEquiv S n).toRingEquiv
    (ferrersTransposeReducedChartEquiv S Dcol) (ferrersTransposeReducedChartEquiv_input S Dcol)
    a (v • b) hT (splittingProductPairing_bijective_smul hv b
      (curvilinearReducedChart_alternate_pairing_bijective S hn b hb))

/-- The determinant descends uniquely and identifies the row algebra with its linear dual. -/
theorem curvilinearRowReducedChart_existsUnique_perfect_alternate :
    ∃! a : Aᵣ →ₗ[Cᵣ] Cᵣ,
      a.comp (orderedChartTautologicalQuotientAlgHom S Dᵣ hn).toLinearMap = orderedChartAlternate S Dᵣ ∧
      Function.Bijective (splittingProductPairing a) := by
  obtain ⟨a, ha⟩ := reducedOrderedChart_alternate_descends S Dᵣ hn
    (curvilinearRowReducedChart_vandermonde_faithful S hn)
  refine ⟨a, ⟨ha, curvilinearRowReducedChart_alternate_pairing_bijective S hn a ha⟩, fun b hb ↦ ?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨p, rfl⟩ := orderedChartTautologicalQuotient_surjective S Dᵣ hn x
  exact (DFunLike.congr_fun hb.1 p).trans (DFunLike.congr_fun ha p).symm

/-- Perfection of row alternation persists under every base change of the row chart. -/
theorem curvilinearRowReducedChart_alternate_pairing_baseChange (T : Type*) [CommRing T] [Algebra Cᵣ T]
    (a : Aᵣ →ₗ[Cᵣ] Cᵣ)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom S Dᵣ hn).toLinearMap = orderedChartAlternate S Dᵣ) :
    Function.Bijective (splittingProductPairing (Module.Dual.baseChange T a)) := by
  let : Module.Free Cᵣ Aᵣ := curvilinearRowReducedChart_free S hn
  let : Module.Finite Cᵣ Aᵣ := curvilinearRowReducedChart_finite S hn
  exact splittingProductPairing_bijective_baseChange T a
    (curvilinearRowReducedChart_alternate_pairing_bijective S hn a ha)

variable [Algebra ℚ S]

end QtSelection.Geometry.Column
