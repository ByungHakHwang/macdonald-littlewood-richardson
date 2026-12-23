import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberCycle

/-!
# Label permutations of geometric points in an ordered fibre

A cycle form over a field determines its multiset of points with
multiplicities. Comparing the finite fibres of two ordered tuples recovers
an actual permutation. Together with the scheme-theoretic cycle identity,
this describes the label allocations at arbitrary field-valued points.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

/-- Tuples enumerating the same multiset differ by a permutation. -/
theorem exists_perm_of_orderedCycle_eq {K : Type u} {n : ℕ}
    (p q : OrderedLabel.{u} n → K × K) (h : orderedCycle p = orderedCycle q) :
    ∃ σ : Equiv.Perm (OrderedLabel.{u} n), ∀ i, q (σ i) = p i := by
  classical
  have hcard (f : OrderedLabel.{u} n → K × K) (y : K × K) :
      Fintype.card {i // f i = y} = (orderedCycle f).count y := by
    have he : Finset.univ.filter (fun i ↦ f i = y) = Finset.univ.filter (fun i ↦ y = f i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact eq_comm
    rw [Fintype.card_subtype, orderedCycle, Multiset.count_map, ← Finset.filter_val]
    exact congrArg Finset.card he
  let e (y : K × K) : {i // p i = y} ≃ {i // q i = y} :=
    Fintype.equivOfCardEq (by rw [hcard, hcard, h])
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

/-- Equality of cycle forms over a domain recovers a label permutation. -/
theorem exists_perm_of_orderedPointForm_eq {K : Type u} [CommRing K] [IsDomain K] {n : ℕ}
    (p q : OrderedLabel.{u} n → K × K) (h : orderedPointForm p = orderedPointForm q) :
    ∃ σ : Equiv.Perm (OrderedLabel.{u} n), ∀ i, q (σ i) = p i :=
  exists_perm_of_orderedCycle_eq p q ((orderedPointForm_eq_iff p q).mp h)

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)
set_option quotPrecheck false
set_option hygiene false
local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Fiber" => orderedChartFiberRing S D K
local notation "f" => IsScalarTower.toAlgHom S Chart K
set_option hygiene true

variable (K : Type u) [Field K] [Algebra S K] [Algebra (CoordinateRing S (ferrersWords D)) K]
variable [IsScalarTower S (CoordinateRing S (ferrersWords D)) K]
variable (L : Type u) [Field L] [Algebra K L]

end QtSelection.Geometry.MonomialChart.Atlas
