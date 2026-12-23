import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalStabilizerImage

/-!
# Full permutation invariants on a reduced ordered chart

An invariant on the reduced ordered chart lifts to an invariant polynomial by
averaging over all label permutations. Polarized power sums generate the
invariant polynomials, and each of those power sums evaluates to a chart scalar.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable MvPolynomial

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "ReducedRing" => reducedOrderedChartRing S D
local notation "Polys" => OrderedCoordinateRing ChartRing n

/-- All permutations of the labels act on the reduced ordered chart. -/
def reducedOrderedChartFullRelabelAction (hn : 0 < n) :
    Equiv.Perm (OrderedLabel.{u} n) →* (ReducedRing →ₐ[ChartRing] ReducedRing) where
  toFun := reducedOrderedChartRelabel S D
  map_one' := reducedOrderedChartRelabel_one S D hn
  map_mul' := reducedOrderedChartRelabel_mul S D hn

@[simp]
theorem reducedOrderedChartFullRelabelAction_apply (hn : 0 < n) (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    reducedOrderedChartFullRelabelAction S D hn σ = reducedOrderedChartRelabel S D σ := rfl

/-- Relabel all polynomial variables by a permutation of the labels. -/
def orderedChartFullPolynomialAction :
    Equiv.Perm (OrderedLabel.{u} n) →* (Polys →ₐ[ChartRing] Polys) where
  toFun σ := rename (fun v : OrderedLabel.{u} n × Bool ↦ (σ v.1, v.2))
  map_one' := rename_id
  map_mul' _ _ := by ext; simp

/-- Evaluation of labelled polynomials commutes with the full permutation action. -/
theorem reducedOrderedChartPolynomialMap_comp_fullAction (hn : 0 < n)
    (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    (reducedOrderedChartPolynomialMap S D hn).comp (orderedChartFullPolynomialAction S D σ) =
      (reducedOrderedChartFullRelabelAction S D hn σ).comp (reducedOrderedChartPolynomialMap S D hn) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, b⟩
  change reducedOrderedChartPolynomialMap S D hn
    (rename (fun v : OrderedLabel.{u} n × Bool ↦ (σ v.1, v.2)) (X (i, b))) =
      reducedOrderedChartRelabel S D σ (reducedOrderedChartPolynomialMap S D hn (X (i, b)))
  rw [rename_X, reducedOrderedChartPolynomialMap_X, reducedOrderedChartPolynomialMap_X,
    reducedOrderedChartRelabel_mk, orderedChartRingRelabel_point, rename_X]

/-- The subalgebra of the reduced ordered chart fixed by every label permutation. -/
def reducedOrderedChartFullInvariantSubalgebra (hn : 0 < n) : Subalgebra ChartRing ReducedRing :=
  fixedSubalgebra (reducedOrderedChartFullRelabelAction S D hn)

/-- The scalar homomorphism into the full fixed subalgebra. -/
def reducedOrderedChartFullScalars (hn : 0 < n) :
    ChartRing →ₐ[ChartRing] reducedOrderedChartFullInvariantSubalgebra S D hn :=
  Algebra.ofId ChartRing _

@[simp]
theorem reducedOrderedChartFullScalars_apply (hn : 0 < n) (a : ChartRing) :
    (reducedOrderedChartFullScalars S D hn a : ReducedRing) = algebraMap ChartRing ReducedRing a := rfl

variable [Algebra ℚ S]

/-- The order of the full label permutation group is a unit in the chart ring. -/
theorem orderedChartFullPerm_card_isUnit : IsUnit (Fintype.card (Equiv.Perm (OrderedLabel.{u} n)) : ChartRing) := by
  have h : IsUnit (Fintype.card (Equiv.Perm (OrderedLabel.{u} n)) : ℚ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simpa only [map_natCast] using h.map ((algebraMap S ChartRing).comp (algebraMap ℚ S))

/-- Every full invariant in the reduced ordered chart has a full invariant polynomial lift. -/
theorem reducedOrderedChartPolynomialMap_full_invariant_lift (hn : 0 < n) {x : ReducedRing}
    (hx : x ∈ reducedOrderedChartFullInvariantSubalgebra S D hn) :
    ∃ p : fixedSubalgebra (orderedChartFullPolynomialAction S D),
      reducedOrderedChartPolynomialMap S D hn (p : Polys) = x := by
  let act := orderedChartFullPolynomialAction S D
  let act' := reducedOrderedChartFullRelabelAction S D hn
  let hcard := orderedChartFullPerm_card_isUnit S D
  let f := reducedOrderedChartPolynomialMap S D hn
  obtain ⟨q, hq⟩ := reducedOrderedChartPolynomialMap_surjective S D hn x
  let xx : fixedSubalgebra act' := ⟨x, hx⟩
  refine ⟨averagingRetraction act hcard q, ?_⟩
  change f (averagingRetraction act hcard q : Polys) = x
  have eqAct (σ : Equiv.Perm (OrderedLabel.{u} n)) : f (act σ q) = act' σ x :=
    (DFunLike.congr_fun (reducedOrderedChartPolynomialMap_comp_fullAction S D hn σ) q).trans
      (congrArg (act' σ) hq)
  calc
    _ = f ((↑hcard.unit⁻¹ : ChartRing) • ∑ σ, act σ q) :=
      congrArg f (coe_averagingRetraction_apply act hcard q)
    _ = (↑hcard.unit⁻¹ : ChartRing) • ∑ σ, f (act σ q) :=
      (f.toLinearMap.map_smul (↑hcard.unit⁻¹ : ChartRing) _).trans
        (congrArg ((↑hcard.unit⁻¹ : ChartRing) • ·) (map_sum f _ _))
    _ = (↑hcard.unit⁻¹ : ChartRing) • ∑ σ, act' σ x :=
      congrArg ((↑hcard.unit⁻¹ : ChartRing) • ·) (Finset.sum_congr rfl (fun σ _ ↦ eqAct σ))
    _ = (averagingRetraction act' hcard xx : ReducedRing) :=
      (coe_averagingRetraction_apply act' hcard xx).symm
    _ = x := congrArg Subtype.val (averagingRetraction_leftInverse act' hcard xx)

/-- Every full invariant is a scalar from the Ferrers chart. -/
theorem reducedOrderedChartFullScalars_surjective (hn : 0 < n) :
    Function.Surjective (reducedOrderedChartFullScalars S D hn) := by
  intro x
  let : Algebra ℚ ChartRing := ((algebraMap S ChartRing).comp (algebraMap ℚ S)).toAlgebra
  obtain ⟨p, hp⟩ := reducedOrderedChartPolynomialMap_full_invariant_lift S D hn x.property
  let f := reducedOrderedChartPolynomialMap S D hn
  let B := (⊥ : Subalgebra ChartRing ReducedRing).comap f
  have hfull (a b : ℕ) : polarizedPowerSum ChartRing n a b ∈ B := by
    obtain ⟨r, hr⟩ := reducedOrderedChartPolynomialMap_powerSum_eq_scalar S D hn a b
    exact Algebra.mem_bot.mpr ⟨r, hr.symm⟩
  have hpB : (p : Polys) ∈ B := invariant_mem_of_powerSums ChartRing B hfull p (by
    intro σ
    exact (mem_fixedSubalgebra (orderedChartFullPolynomialAction S D)).mp p.property σ)
  change f (p : Polys) ∈ (⊥ : Subalgebra ChartRing ReducedRing) at hpB
  obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hpB
  exact ⟨a, Subtype.ext (ha.trans hp)⟩

/-- The full fixed subalgebra is exactly the image of the chart scalars. -/
theorem reducedOrderedChartFullInvariantSubalgebra_eq_bot (hn : 0 < n) :
    reducedOrderedChartFullInvariantSubalgebra S D hn = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨a, ha⟩ := reducedOrderedChartFullScalars_surjective S D hn ⟨x, hx⟩
  exact Algebra.mem_bot.mpr ⟨a, congrArg Subtype.val ha⟩

end QtSelection.Geometry.MonomialChart.Atlas
