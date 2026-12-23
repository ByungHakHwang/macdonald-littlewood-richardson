import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalFactor
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalInvariantBridge
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalRankBridge

/-!
# The tautological factor and stabilizer invariants

The tautological factor at a label takes values in the invariants of its
stabilizer. The alternation retraction makes this map injective even after
arbitrary base change. A field fibre whose fixed subalgebra has dimension `n`
then identifies with the tautological quotient in that fibre.
-/

universe u

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "TautRing" => Plane (R := ChartRing) ⧸ orderedChartTautologicalIdeal S D
local notation "ReducedRing" => reducedOrderedChartRing S D

/-- The subalgebra of the reduced ordered chart fixed by all permutations stabilizing a label. -/
def reducedOrderedChartStabilizerSubalgebra (i : OrderedLabel.{u} n) :
    Subalgebra ChartRing ReducedRing :=
  ⨅ σ : {σ : Equiv.Perm (OrderedLabel.{u} n) // σ i = i},
    AlgHom.equalizer (reducedOrderedChartRelabel S D σ.val) (AlgHom.id ChartRing ReducedRing)

@[simp]
theorem mem_reducedOrderedChartStabilizerSubalgebra (i : OrderedLabel.{u} n) (x : ReducedRing) :
    x ∈ reducedOrderedChartStabilizerSubalgebra S D i ↔
      ∀ σ : Equiv.Perm (OrderedLabel.{u} n), σ i = i → reducedOrderedChartRelabel S D σ x = x := by
  simp [reducedOrderedChartStabilizerSubalgebra, AlgHom.mem_equalizer]

/-- The tautological quotient at a label maps to the stabilizer invariants. -/
theorem reducedOrderedChartLabelMap_mem_stabilizer (hn : 0 < n) (i : OrderedLabel.{u} n) (x : TautRing) :
    reducedOrderedChartLabelMap S D hn i x ∈ reducedOrderedChartStabilizerSubalgebra S D i := by
  refine (mem_reducedOrderedChartStabilizerSubalgebra S D i _).mpr (fun σ hσ ↦ ?_)
  have h := DFunLike.congr_fun (reducedOrderedChartRelabel_comp_labelMap S D hn σ i) x
  exact h.trans (congrArg (fun j ↦ reducedOrderedChartLabelMap S D hn j x) hσ)

/-- The tautological map into the stabilizer's fixed subalgebra. -/
def reducedOrderedChartLabelToStabilizer (hn : 0 < n) (i : OrderedLabel.{u} n) :
    TautRing →ₐ[ChartRing] reducedOrderedChartStabilizerSubalgebra S D i :=
  (reducedOrderedChartLabelMap S D hn i).codRestrict _ (reducedOrderedChartLabelMap_mem_stabilizer S D hn i)

/-- Change the base algebra in the labelled tautological map. -/
def reducedOrderedChartLabelMapBaseChange (T : Type*) [CommRing T] [Algebra ChartRing T]
    (hn : 0 < n) (i : OrderedLabel.{u} n) :
    (T ⊗[ChartRing] TautRing) →ₐ[T] (T ⊗[ChartRing] ReducedRing) :=
  Algebra.TensorProduct.map (AlgHom.id T T) (reducedOrderedChartLabelMap S D hn i)

/-- Relabelling commutes with extension of the base algebra. -/
def reducedOrderedChartRelabelBaseChange (T : Type*) [CommRing T] [Algebra ChartRing T]
    (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    (T ⊗[ChartRing] ReducedRing) →ₐ[T] (T ⊗[ChartRing] ReducedRing) :=
  Algebra.TensorProduct.map (AlgHom.id T T) (reducedOrderedChartRelabel S D σ)

@[simp]
theorem reducedOrderedChartRelabelBaseChange_comp_labelMapBaseChange
    (T : Type*) [CommRing T] [Algebra ChartRing T] (hn : 0 < n)
    (σ : Equiv.Perm (OrderedLabel.{u} n)) (i : OrderedLabel.{u} n) :
    (reducedOrderedChartRelabelBaseChange S D T σ).comp (reducedOrderedChartLabelMapBaseChange S D T hn i) =
      reducedOrderedChartLabelMapBaseChange S D T hn (σ i) := by
  unfold reducedOrderedChartRelabelBaseChange reducedOrderedChartLabelMapBaseChange
  rw [← Algebra.TensorProduct.map_id_comp, reducedOrderedChartRelabel_comp_labelMap]

end QtSelection.Geometry.MonomialChart.Atlas
