import QtSelection.Geometry.Column.AxisSwapReduced
import QtSelection.Geometry.Column.ChartFiberEquiv
import QtSelection.Geometry.Column.MonomialTransposePoint
import Mathlib.Logic.Equiv.Bool

/-!
# Axis exchange on the actual monomial isospectral fibres

Coordinate exchange on the reduced ordered chart is compatible with the
monomial chart points. On the fibres it gives an algebra isomorphism
exchanging the two coordinates of every ordered label.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Column

universe u

variable (K : Type u) [Field K] (μ : YoungDiagram)

local notation "D" => diagramFerrersIndex μ
local notation "E" => ferrersTransposeIndex (diagramFerrersIndex μ)
local notation "hcard" => YoungDiagram.card_transpose μ
local notation "q" => monomialChartPointOfCard K (YoungDiagram.transpose μ) (YoungDiagram.card_transpose μ)

/-- Identify the labels of the transposed diagram with the original labels using
the common number of cells. -/
def diagramTransposeLabelEquiv (_ : Type u) (ν : YoungDiagram) :
    OrderedLabel.{u} ν.transpose.card ≃ OrderedLabel.{u} ν.card :=
  Equiv.ulift.trans ((finCongr (YoungDiagram.card_transpose ν)).trans Equiv.ulift.symm)

local notation "axes" => Equiv.prodCongr (Equiv.refl (OrderedLabel μ.card)) Equiv.boolNot

private def monomialFiberTransposeCardEquiv :
    chartFiberAt K E q ≃ₐ[K] monomialIsospectralFiberRing K μ :=
  chartFiberAtEquiv K D E (monomialChartPoint K μ) q
    (ferrersTransposeChartAlgEquiv K D) (ferrersTransposeReducedChartEquiv K D)
    (monomialChartPoint_comp_ferrersTransposeChartAlgEquiv K μ)
    (ferrersTransposeReducedChartEquiv_input K D) axes
    (fun ⟨i, b⟩ ↦ ferrersTransposeReducedChartEquiv_point_X K D i b)

private theorem monomialFiberTransposeCardEquiv_coordinate (i : OrderedLabel.{u} μ.card) (b : Bool) :
    monomialFiberTransposeCardEquiv K μ (chartFiberAtCoordinate K E q (i, b)) =
      monomialIsospectralFiberCoordinate K μ (i, !b) :=
  chartFiberAtEquiv_coordinate K D E _ _ _ _ _ _ _ _ (i, b)

/-- The fibre over a transposed diagram is the original fibre with axes exchanged. -/
def monomialIsospectralFiberTransposeEquiv :
    monomialIsospectralFiberRing K μ.transpose ≃ₐ[K] monomialIsospectralFiberRing K μ :=
  (monomialIsospectralFiberRingOfCardEquiv K μ.transpose hcard).symm.trans
    (monomialFiberTransposeCardEquiv K μ)

@[simp]
theorem monomialIsospectralFiberTransposeEquiv_coordinate (i : OrderedLabel.{u} μ.transpose.card) (b : Bool) :
    monomialIsospectralFiberTransposeEquiv K μ (monomialIsospectralFiberCoordinate K μ.transpose (i, b)) =
      monomialIsospectralFiberCoordinate K μ (diagramTransposeLabelEquiv K μ i, !b) := by
  let g := monomialIsospectralFiberRingOfCardEquiv K μ.transpose hcard
  have h : g.symm (monomialIsospectralFiberCoordinate K μ.transpose (i, b)) =
      chartFiberAtCoordinate K E q (diagramTransposeLabelEquiv K μ i, b) := by
    apply g.injective
    rw [g.apply_symm_apply]
    change monomialIsospectralFiberCoordinate K μ.transpose (i, b) =
      g (@orderedChartFiberCoordinate K _ μ.card
        ⟨⟨μ.transpose, hcard⟩⟩ K _ (AlgHom.toRingHom q).toAlgebra (diagramTransposeLabelEquiv K μ i, b))
    have hForm := monomialIsospectralFiberRingOfCardEquiv_coordinate K μ.transpose hcard
      (diagramTransposeLabelEquiv K μ i) b
    change g _ = _ at hForm
    have hi : Equiv.ulift.symm (Fin.cast (Eq.symm hcard) ((diagramTransposeLabelEquiv K μ) i).down) = i := by
      apply ULift.ext
      apply Fin.ext
      rfl
    rw [hForm, hi]
  change monomialFiberTransposeCardEquiv K μ (g.symm (monomialIsospectralFiberCoordinate K μ.transpose (i, b))) = _
  rw [h]
  exact monomialFiberTransposeCardEquiv_coordinate K μ (diagramTransposeLabelEquiv K μ i) b

end QtSelection.Geometry.MonomialChart.Atlas
