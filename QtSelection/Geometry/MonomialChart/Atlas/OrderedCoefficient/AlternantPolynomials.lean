import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.AlternantCoordinates

/-!
# Polynomial alternants on the ordered Ferrers chart
-/

noncomputable section

open Matrix MvPolynomial

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)

local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing S D
local notation "J" => orderedChartTautologicalIdeal S D
local notation "b" => orderedChartTautologicalBasis S D

/-- The original ordered coordinate functions on a reduced Ferrers chart. -/
def reducedOrderedChartOrderedHom : OrderedCoordinateRing S n →+* Reduced :=
  (Ideal.Quotient.mk (nilradical (orderedChartRing S D))).comp (orderedChartPointHom S D)

/-- The ordinary alternating polynomial given by a list of plane monomials. -/
def orderedPolynomialAlternant (w : OrderedLabel.{u} n → ℕ × ℕ) : OrderedCoordinateRing S n :=
  (Matrix.of (fun i j : OrderedLabel.{u} n ↦
    (X (i, false) : OrderedCoordinateRing S n) ^ (w j).1 * X (i, true) ^ (w j).2)).det

private theorem reducedOrderedChartLabelMap_mk_X (i : OrderedLabel.{u} n) (v : PlaneVar) :
    reducedOrderedChartLabelMap S D hn i (Ideal.Quotient.mk J (X v)) =
      reducedOrderedChartOrderedHom S D (X (i, match v with | .x => false | .y => true)) := by
  cases v <;> simp only [reducedOrderedChartLabelMap, AlgHom.comp_apply,
    orderedChartLabelledInclusion_mk, orderedChartLabelRename, rename_X]
  all_goals
    change orderedChartTautologicalQuotient S D hn (Ideal.Quotient.mk _ (X _)) = _
    rw [orderedChartTautologicalQuotient_mk, orderedChartPolynomialEval, eval₂Hom_X']
    rfl

/-- A polynomial alternant restricts to the determinant of the same
monomials evaluated in the labelled tautological factors. -/
theorem reducedOrderedChartOrderedHom_alternant (w : OrderedLabel.{u} n → ℕ × ℕ) :
    reducedOrderedChartOrderedHom S D (orderedPolynomialAlternant S w) =
      (Matrix.of (fun i j : OrderedLabel.{u} n ↦
        reducedOrderedChartLabelMap S D hn i (Ideal.Quotient.mk J (MonomialChart.word (w j))))).det := by
  unfold orderedPolynomialAlternant
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change reducedOrderedChartOrderedHom S D (X (i, false) ^ (w j).1 * X (i, true) ^ (w j).2) =
    reducedOrderedChartLabelMap S D hn i (Ideal.Quotient.mk J (MonomialChart.word (w j)))
  rw [MonomialChart.word, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow,
    map_mul, map_pow, map_pow, reducedOrderedChartLabelMap_mk_X, reducedOrderedChartLabelMap_mk_X]

/-- The distinguished chart determinant is the polynomial alternant of its
Ferrers monomial basis. -/
theorem reducedOrderedChartVandermonde_eq_alternant :
    reducedOrderedChartVandermonde S D hn =
      reducedOrderedChartOrderedHom S D (orderedPolynomialAlternant S (ferrersWords D)) := by
  rw [reducedOrderedChartOrderedHom_alternant S D hn, ← orderedChartEvaluationMatrix_det S D hn]
  apply congrArg Matrix.det
  ext i j
  change reducedOrderedChartLabelMap S D hn i (b j) = _
  rw [orderedChartTautologicalBasis, ChartIdeal.basis_apply, Matrix.of_apply]

/-- Each tautological coefficient of a monomial is a ratio of two exact
ordered polynomial alternants, expressed as a denominator-cleared identity. -/
theorem reducedOrderedChartVandermonde_mul_word_repr (e : ℕ × ℕ) (j : OrderedLabel.{u} n) :
    reducedOrderedChartVandermonde S D hn *
      algebraMap Chart Reduced ((b).repr (Ideal.Quotient.mk J (MonomialChart.word e)) j) =
      reducedOrderedChartOrderedHom S D
        (orderedPolynomialAlternant S (Function.update (ferrersWords D) j e)) := by
  rw [orderedChartVandermonde_mul_repr, reducedOrderedChartOrderedHom_alternant S D hn]
  apply congrArg Matrix.det
  ext i k
  by_cases hkj : k = j
  · subst k
    rw [Matrix.updateCol_self, Matrix.of_apply, Function.update_self]
  · rw [Matrix.updateCol_ne hkj, Matrix.of_apply, Function.update_of_ne hkj]
    change reducedOrderedChartLabelMap S D hn i (b k) = _
    rw [orderedChartTautologicalBasis, ChartIdeal.basis_apply]

end QtSelection.Geometry.MonomialChart.Atlas
