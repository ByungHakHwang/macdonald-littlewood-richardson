import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiber
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalStabilizer
import Mathlib.RepresentationTheory.Basic

/-!
# Permutations of labels in an isospectral chart fibre
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable MvPolynomial

universe u

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)
variable (R : Type u) [CommRing R] [Algebra (CoordinateRing S (ferrersWords D)) R]

local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Fiber" => orderedChartFiberRing S D R

/-- Relabelling on the coordinate algebra of the base-changed isospectral chart. -/
abbrev orderedChartFiberRelabel (σ : Equiv.Perm (OrderedLabel.{u} n)) : Fiber →ₐ[R] Fiber :=
  reducedOrderedChartRelabelBaseChange S D R σ

@[simp]
theorem orderedChartFiberRelabel_one (hn : 0 < n) :
    orderedChartFiberRelabel S D R 1 = AlgHom.id R Fiber := by
  unfold orderedChartFiberRelabel reducedOrderedChartRelabelBaseChange
  rw [reducedOrderedChartRelabel_one S D hn, Algebra.TensorProduct.map_id]

theorem orderedChartFiberRelabel_mul (hn : 0 < n) (σ τ : Equiv.Perm (OrderedLabel.{u} n)) :
    orderedChartFiberRelabel S D R (σ * τ) =
      (orderedChartFiberRelabel S D R σ).comp (orderedChartFiberRelabel S D R τ) := by
  unfold orderedChartFiberRelabel reducedOrderedChartRelabelBaseChange
  rw [reducedOrderedChartRelabel_mul S D hn, Algebra.TensorProduct.map_id_comp]

@[simp]
theorem orderedChartFiberRelabel_coordinate (σ : Equiv.Perm (OrderedLabel.{u} n))
    (v : OrderedLabel.{u} n × Bool) :
    orderedChartFiberRelabel S D R σ (orderedChartFiberCoordinate S D R v) =
      orderedChartFiberCoordinate S D R (σ v.1, v.2) := by
  change Algebra.TensorProduct.map (AlgHom.id R R) (reducedOrderedChartRelabel S D σ)
      (1 ⊗ₜ[Chart] Ideal.Quotient.mk _ (orderedChartPointHom S D (X v))) =
    1 ⊗ₜ[Chart] Ideal.Quotient.mk _ (orderedChartPointHom S D (X (σ v.1, v.2)))
  rw [Algebra.TensorProduct.map_tmul, map_one, reducedOrderedChartRelabel_mk,
    orderedChartRingRelabel_point, rename_X]

/-- A permutation of the labels induces an automorphism of the fibre algebra. -/
def orderedChartFiberRelabelEquiv (hn : 0 < n) (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    Fiber ≃ₐ[R] Fiber :=
  AlgEquiv.ofAlgHom (orderedChartFiberRelabel S D R σ) (orderedChartFiberRelabel S D R σ⁻¹)
    (by rw [← orderedChartFiberRelabel_mul S D R hn, mul_inv_cancel, orderedChartFiberRelabel_one S D R hn])
    (by rw [← orderedChartFiberRelabel_mul S D R hn, inv_mul_cancel, orderedChartFiberRelabel_one S D R hn])

/-- The representation on the actual isospectral fibre algebra by label permutations. -/
def orderedChartFiberLabelRepresentation (hn : 0 < n) :
    Representation R (Equiv.Perm (OrderedLabel.{u} n)) Fiber where
  toFun σ := (orderedChartFiberRelabel S D R σ).toLinearMap
  map_one' := by rw [orderedChartFiberRelabel_one S D R hn]; rfl
  map_mul' σ τ := by rw [orderedChartFiberRelabel_mul S D R hn]; rfl

@[simp]
theorem orderedChartFiberLabelRepresentation_coordinate (hn : 0 < n)
    (σ : Equiv.Perm (OrderedLabel.{u} n)) (v : OrderedLabel.{u} n × Bool) :
    orderedChartFiberLabelRepresentation S D R hn σ (orderedChartFiberCoordinate S D R v) =
      orderedChartFiberCoordinate S D R (σ v.1, v.2) :=
  orderedChartFiberRelabel_coordinate S D R σ v

/-- Evaluation of the labelled polynomial ring is equivariant under relabelling. -/
theorem orderedChartFiberEval_comp_relabel (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    (orderedChartFiberEval S D R).comp (rename (fun v : OrderedLabel.{u} n × Bool ↦ (σ v.1, v.2))) =
      (orderedChartFiberRelabel S D R σ).comp (orderedChartFiberEval S D R) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, rename_X, orderedChartFiberEval, aeval_X, orderedChartFiberRelabel_coordinate]

end QtSelection.Geometry.MonomialChart.Atlas
