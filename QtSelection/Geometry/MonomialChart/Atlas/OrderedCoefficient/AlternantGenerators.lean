import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.AlternantPolynomials

/-!
# Chart generators as ratios of labelled polynomial alternants
-/

noncomputable section

open Matrix MvPolynomial

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "J" => orderedChartTautologicalIdeal S D
local notation "b" => orderedChartTautologicalBasis S D

/-- A chart generator is the indicated basis coordinate of the given monomial.
The matrix entries read multiplication by a coordinate, and the vector
entries read the unit. -/
def alternantGeneratorWord : Variable (OrderedLabel.{u} n) → OrderedLabel.{u} n × (ℕ × ℕ)
  | .x i j => (i, ((ferrersWords D j).1 + 1, (ferrersWords D j).2))
  | .y i j => (i, ((ferrersWords D j).1, (ferrersWords D j).2 + 1))
  | .vector i => (i, (0, 0))

/-- The universal matrix chart's orbit reads the coordinates in the ordinary
tautological Ferrers basis. -/
theorem ferrersBasis_repr_eq_universalOrbit (p : Plane (R := Chart)) (i : OrderedLabel.{u} n) :
    (b).repr (Ideal.Quotient.mk J p) i =
      ((pointOfHom (AlgHom.id S Chart)).toOperators.orbit p) i := by
  let P := pointOfHom (AlgHom.id S Chart)
  let O := P.toOperators
  have hB : b = O.quotientBasis := by
    apply DFunLike.ext
    intro j
    have hb := ChartIdeal.basis_apply (homEquivChartIdeal (AlgHom.id S Chart)) j
    exact hb.trans (O.quotientBasis_apply j).symm
  rw [hB, Operators.quotientBasis, Module.Basis.map_repr, LinearEquiv.symm_symm]
  change (Pi.basisFun Chart (OrderedLabel.{u} n)).repr
    (O.quotientEquiv (Ideal.Quotient.mk O.ideal p)) i = O.orbit p i
  rw [Operators.quotientEquiv_mk, Pi.basisFun_repr]

/-- The universal polynomial generators of the Hilbert chart are the basis
coordinates of the corresponding multiplication and unit elements. -/
theorem ferrersChartGenerator_eq_repr (v : Variable (OrderedLabel.{u} n)) :
    Ideal.Quotient.mk (equationIdeal S (ferrersWords D)) (X v) =
      (b).repr (Ideal.Quotient.mk J (MonomialChart.word (alternantGeneratorWord D v).2))
        (alternantGeneratorWord D v).1 := by
  let P := pointOfHom (AlgHom.id S Chart)
  let O := P.toOperators
  rw [ferrersBasis_repr_eq_universalOrbit S D]
  cases v with
  | vector i =>
    change P.vector i = O.orbit (MonomialChart.word (0, 0)) i
    rw [show MonomialChart.word (R := Chart) (0, 0) = 1 by simp [MonomialChart.word],
      ← Operators.quotientEquiv_mk, map_one, Operators.quotientEquiv_one]
    rfl
  | x i j =>
    let w := ferrersWords D j
    have h : MonomialChart.word (R := Chart) (w.1 + 1, w.2) =
        X PlaneVar.x * MonomialChart.word w := by
      simp [MonomialChart.word, pow_succ', mul_assoc]
    change P.x i j = O.orbit (MonomialChart.word (w.1 + 1, w.2)) i
    rw [h, ← Operators.quotientEquiv_mk, map_mul, Operators.quotientEquiv_x_mul,
      Operators.quotientEquiv_mk, Operators.orbit_word, Pi.basisFun_apply]
    change P.x i j = (Matrix.toLinAlgEquiv' P.x (Pi.single j 1)) i
    rw [Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  | y i j =>
    let w := ferrersWords D j
    have h : MonomialChart.word (R := Chart) (w.1, w.2 + 1) =
        X PlaneVar.y * MonomialChart.word w := by
      simp [MonomialChart.word, pow_succ', mul_left_comm]
    change P.y i j = O.orbit (MonomialChart.word (w.1, w.2 + 1)) i
    rw [h, ← Operators.quotientEquiv_mk, map_mul, Operators.quotientEquiv_y_mul,
      Operators.quotientEquiv_mk, Operators.orbit_word, Pi.basisFun_apply]
    change P.y i j = (Matrix.toLinAlgEquiv' P.y (Pi.single j 1)) i
    rw [Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_single_one, Matrix.col_apply]

/-- Multiplying any universal Ferrers chart generator by the distinguished
alternant gives an ordinary polynomial alternant in the ordered points. -/
theorem reducedOrderedChartVandermonde_mul_generator (hn : 0 < n) (v : Variable (OrderedLabel.{u} n)) :
    reducedOrderedChartVandermonde S D hn * algebraMap Chart (reducedOrderedChartRing S D)
      (Ideal.Quotient.mk (equationIdeal S (ferrersWords D)) (X v)) =
      reducedOrderedChartOrderedHom S D
        (orderedPolynomialAlternant S (Function.update (ferrersWords D)
          (alternantGeneratorWord D v).1 (alternantGeneratorWord D v).2)) := by
  rw [ferrersChartGenerator_eq_repr S D v, reducedOrderedChartVandermonde_mul_word_repr]

end QtSelection.Geometry.MonomialChart.Atlas
