import QtSelection.Geometry.Character.ChartFiberSoclePairing
import QtSelection.Geometry.Character.PunctualFiberLocal
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.HaimanLabelInvariants

/-!
# The determinant pairing on actual punctual geometric fibres

A punctual isospectral fibre has a local coordinate ring with residue field
the geometric field. The descended determinant induces a perfect pairing
exactly when the local socle has dimension one.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open Column MonomialChart.Atlas MonomialChart.Representable

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing S D
local notation "Fiber" => orderedChartFiberRing S D K
local notation "f" => IsScalarTower.toAlgHom S Chart K
set_option hygiene true

variable (S : Type u) [CommRing S] (K : Type u) [Field K] [Algebra S K]
variable {n : ℕ} (D : FerrersIndex.{u} n)
variable [Algebra (CoordinateRing S (ferrersWords D)) K]
variable [IsScalarTower S (CoordinateRing S (ferrersWords D)) K] [Algebra ℚ S]

/-- The socle of the actual punctual ordered fibre at the given geometric point. -/
def orderedChartPunctualFiberSocle (h : 0 < n) (c : K × K)
    (hCycle : (pointOfHom f).cycleForm = orderedPointForm (fun _ : OrderedLabel.{u} n ↦ c)) :
    Submodule K Fiber := by
  letI : IsLocalRing Fiber := orderedChartPunctualFiberRing_isLocalRing S K D h c hCycle
  exact localAlgebraSocle K Fiber

/-- For the descended alternating functional at a punctual geometric point,
the multiplication pairing is perfect exactly when the socle is one-dimensional. -/
theorem orderedChartPunctualFiberAlternate_pairing_bijective_iff_socle [CharZero K]
    (h : 0 < n) (c : K × K)
    (hCycle : (pointOfHom f).cycleForm = orderedPointForm (fun _ : OrderedLabel.{u} n ↦ c))
    (hV : Function.Injective (fun r : Chart ↦ r • reducedOrderedChartVandermonde S D h))
    (a : Reduced →ₗ[Chart] Chart)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom S D h).toLinearMap =
      orderedChartAlternate S D) :
    Function.Bijective (splittingProductPairing (orderedChartFiberAlternate S D K a)) ↔
      Module.finrank K (orderedChartPunctualFiberSocle S K D h c hCycle) = 1 := by
  let : IsLocalRing Fiber := orderedChartPunctualFiberRing_isLocalRing S K D h c hCycle
  exact orderedChartFiberAlternate_pairing_bijective_iff_socle S D K h a ha hV
    (orderedChartPunctualFiberRing_exists_scalar_sub_mem_maximalIdeal S K D h c hCycle)

/-- On an actual punctual geometric fibre, the unique descended determinant
induces a perfect multiplication pairing exactly when the socle has dimension one. -/
theorem orderedChartPunctualFiber_existsUnique_perfectAlternate_iff_socle [CharZero K]
    (h : 0 < n) (c : K × K)
    (hCycle : (pointOfHom f).cycleForm = orderedPointForm (fun _ : OrderedLabel.{u} n ↦ c))
    (hV : Function.Injective (fun r : Chart ↦ r • reducedOrderedChartVandermonde S D h)) :
    (∃! a : Reduced →ₗ[Chart] Chart,
      a.comp (orderedChartTautologicalQuotientAlgHom S D h).toLinearMap = orderedChartAlternate S D ∧
        Function.Bijective (splittingProductPairing (orderedChartFiberAlternate S D K a))) ↔
      Module.finrank K (orderedChartPunctualFiberSocle S K D h c hCycle) = 1 := by
  have hPairing a ha :=
    orderedChartPunctualFiberAlternate_pairing_bijective_iff_socle S K D h c hCycle hV a ha
  constructor
  · rintro ⟨a, ⟨ha, hp⟩, -⟩
    exact (hPairing a ha).mp hp
  · intro hdim
    obtain ⟨a, ha⟩ := reducedOrderedChart_alternate_descends S D h hV
    refine ⟨a, ⟨ha, (hPairing a ha).mpr hdim⟩, fun b hb ↦ ?_⟩
    apply LinearMap.ext
    intro x
    obtain ⟨q, rfl⟩ := orderedChartTautologicalQuotient_surjective S D h x
    exact (DFunLike.congr_fun hb.1 q).trans (DFunLike.congr_fun ha q).symm

section AlgebraicallyClosed

variable (L : Type u) [Field L] [Algebra ℚ L] [IsAlgClosed L]
variable {m : ℕ} (E : FerrersIndex.{u} m)
local notation "BaseChart" => CoordinateRing L (ferrersWords E)
local notation "BaseReduced" => reducedOrderedChartRing L E

/-- Over an algebraically closed characteristic-zero base, the punctual
criterion applies to every field extension of the base. -/
theorem orderedChartPunctualFiber_existsUnique_perfectAlternate_iff_socle_of_isAlgClosed_base
    (T : Type u) [Field T] [Algebra L T]
    [Algebra (CoordinateRing L (ferrersWords E)) T] [IsScalarTower L (CoordinateRing L (ferrersWords E)) T]
    (h : 0 < m) (c : T × T)
    (hCycle : (pointOfHom (IsScalarTower.toAlgHom L BaseChart T)).cycleForm =
      orderedPointForm (fun _ : OrderedLabel.{u} m ↦ c)) :
    (∃! a : BaseReduced →ₗ[BaseChart] BaseChart,
      a.comp (orderedChartTautologicalQuotientAlgHom L E h).toLinearMap = orderedChartAlternate L E ∧
        Function.Bijective (splittingProductPairing (orderedChartFiberAlternate L E T a))) ↔
      Module.finrank T (orderedChartPunctualFiberSocle L T E h c hCycle) = 1 := by
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  let : CharZero T := charZero_of_injective_ringHom
    (((algebraMap L T).comp (algebraMap ℚ L)).injective)
  let : IsDomain BaseChart := ferrersChart_isDomain_of_isIntegral L E h
  exact orderedChartPunctualFiber_existsUnique_perfectAlternate_iff_socle L T E h c hCycle
    (reducedOrderedChartVandermonde_faithful_of_domain_grid L E h)

variable [Algebra (CoordinateRing L (ferrersWords E)) L]
variable [IsScalarTower L (CoordinateRing L (ferrersWords E)) L]

/-- At any punctual point over an algebraically closed characteristic-zero
field the descended determinant has a perfect multiplication pairing
exactly when the actual fibre's socle has dimension one. -/
theorem orderedChartPunctualFiber_existsUnique_perfectAlternate_iff_socle_isAlgClosed
    (h : 0 < m) (c : L × L)
    (hCycle : (pointOfHom (IsScalarTower.toAlgHom L BaseChart L)).cycleForm =
      orderedPointForm (fun _ : OrderedLabel.{u} m ↦ c)) :
    (∃! a : BaseReduced →ₗ[BaseChart] BaseChart,
      a.comp (orderedChartTautologicalQuotientAlgHom L E h).toLinearMap = orderedChartAlternate L E ∧
        Function.Bijective (splittingProductPairing (orderedChartFiberAlternate L E L a))) ↔
      Module.finrank L (orderedChartPunctualFiberSocle L L E h c hCycle) = 1 :=
  orderedChartPunctualFiber_existsUnique_perfectAlternate_iff_socle_of_isAlgClosed_base L E L h c hCycle

end AlgebraicallyClosed

end QtSelection.Geometry.Character
