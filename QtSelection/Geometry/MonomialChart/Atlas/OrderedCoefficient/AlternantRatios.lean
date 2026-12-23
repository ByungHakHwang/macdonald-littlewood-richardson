import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.AlternantPolynomials
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.HaimanLabelInvariants

/-!
# Alternant ratios are chart scalars
-/

noncomputable section

open Matrix

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing S D
local notation "J" => orderedChartTautologicalIdeal S D

/-- Permuting the ordered labels multiplies every polynomial alternant by
the sign of the label permutation. -/
theorem reducedOrderedChartRelabel_polynomialAlternant (hn : 0 < n) (w : OrderedLabel.{u} n → ℕ × ℕ)
    (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    reducedOrderedChartRelabel S D σ (reducedOrderedChartOrderedHom S D (orderedPolynomialAlternant S w)) =
      Equiv.Perm.sign σ • reducedOrderedChartOrderedHom S D (orderedPolynomialAlternant S w) := by
  rw [reducedOrderedChartOrderedHom_alternant S D hn w]
  let E : Matrix (OrderedLabel.{u} n) (OrderedLabel.{u} n) Reduced :=
    Matrix.of fun i j ↦
      reducedOrderedChartLabelMap S D hn i (Ideal.Quotient.mk J (MonomialChart.word (w j)))
  let g := reducedOrderedChartRelabel S D σ
  have hE : g.toRingHom.mapMatrix E = E.submatrix σ id := by
    ext i j
    let a := Ideal.Quotient.mk J (MonomialChart.word (w j))
    change g (reducedOrderedChartLabelMap S D hn i a) = reducedOrderedChartLabelMap S D hn (σ i) a
    exact DFunLike.congr_fun (reducedOrderedChartRelabel_comp_labelMap S D hn σ i) a
  change g E.det = Equiv.Perm.sign σ • E.det
  calc
    _ = (g.toRingHom.mapMatrix E).det := RingHom.map_det g.toRingHom E
    _ = _ := by rw [hE, Matrix.det_permute, Units.smul_def, zsmul_eq_mul]

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- Every polynomial alternant is a unique scalar multiple of the chart's
distinguished alternant. -/
theorem reducedOrderedChart_polynomialAlternant_existsUnique_ratio
    (D : FerrersIndex.{u} n) (hn : 0 < n) (w : OrderedLabel.{u} n → ℕ × ℕ) :
    ∃! a : CoordinateRing K (ferrersWords D),
      reducedOrderedChartOrderedHom K D (orderedPolynomialAlternant K w) =
        a • reducedOrderedChartVandermonde K D hn :=
  (reducedOrderedChart_isSign_iff_existsUnique K D hn _).mp
    (reducedOrderedChartRelabel_polynomialAlternant K D hn w)

end QtSelection.Geometry.MonomialChart.Atlas
