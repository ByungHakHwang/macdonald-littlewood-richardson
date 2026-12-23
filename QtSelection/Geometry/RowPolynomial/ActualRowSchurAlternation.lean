import QtSelection.Geometry.RowPolynomial.ActualRowAlternationDeterminant
import QtSelection.Geometry.RowPolynomial.ChartAlternatingSchur

/-!
# Alternation extracts one Schur factor on the actual row chart

The staircase factor and the monomials of the unselected basis columns
give a fixed multiplier. Pairing a labelled Schur factor and its
denominators against it extracts the chosen row product.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.RowPolynomials

open MonomialChart MonomialChart.Atlas MonomialChart.Representable

universe u

variable (K : Type u) [Field K] {n height s t : ℕ}
variable (D : FerrersIndex.{u} n) (hn : 0 < n)
set_option quotPrecheck false
set_option hygiene false
local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Fiber" => orderedChartFiberRing K D R
set_option hygiene true

variable (R : Type u) [CommRing R] [Nontrivial R] [Algebra K R] [Algebra ℚ R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]

local notation:max "xx" l:max => orderedChartFiberCoordinate K D R (l, false)
local notation:max "yy" l:max => orderedChartFiberCoordinate K D R (l, true)

variable (rows : RowPolynomials R height)

private def unmarkedMonomial (e : Fin s ⊕ Fin t ≃ OrderedLabel.{u} n) :
    MvPolynomial (Fin t × Bool) R :=
  ∏ i : Fin t, MvPolynomial.X (i, false) ^ (ferrersWords D (e (Sum.inr i))).1 *
    MvPolynomial.X (i, true) ^ (ferrersWords D (e (Sum.inr i))).2

open Classical in
/-- The Schur extraction identity in the scalar-extended ordered chart. -/
theorem orderedChartFiberAlternate_schurRowProduct
    (hI : (homEquivChartIdeal (exponents := ferrersWords D)
      (IsScalarTower.toAlgHom K Chart R)).val = rows.namedIdeal)
    (a : Module.Dual Chart (reducedOrderedChartRing K D))
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap =
      orderedChartAlternate K D)
    (u₀ : R) (inv : OrderedLabel.{u} n → Fiber)
    (hInv : ∀ l, inv l * (algebraMap R Fiber u₀ - xx l) = 1)
    (unit : ℕ → Rˣ) (hUnit : ∀ i, (unit i : R) = (rows.polynomial i).eval u₀)
    (idx : OrderedLabel.{u} n ≃ (Σ i : Fin height, Fin (rows.polynomial i).natDegree))
    (hIdx : ∀ l, ferrersWords D l = ((idx l).2.val, (idx l).1.val))
    (e : Fin s ⊕ Fin t ≃ OrderedLabel.{u} n) (sel : Fin s ↪ Fin height)
    (hLeft : ∀ i, (idx (e (Sum.inl i))).1 = sel i ∧
      (idx (e (Sum.inl i))).2.val + 1 = (rows.polynomial (idx (e (Sum.inl i))).1).natDegree)
    (hRight : ∀ i, ¬ ((idx (e (Sum.inr i))).1 ∈ Finset.univ.map sel ∧
      (idx (e (Sum.inr i))).2.val + 1 = (rows.polynomial (idx (e (Sum.inr i))).1).natDegree))
    (chosen tested : YoungDiagram) (hChosen : chosen.colLen 0 ≤ s)
    (hRows : ∀ i, (sel i).val = chosen.betaNumber s i)
    (hPos : ∀ i, 0 < (rows.polynomial (sel i)).natDegree) :
    (Module.Dual.baseChange R a)
      ((((∏ i : Fin s, inv (e (Sum.inl i))) *
          MvPolynomial.aeval (fun i : Fin s ↦ yy (e (Sum.inl i))) (TauCeti.diagramSchurPoly s R tested)) *
        (∏ i : Fin s, yy (e (Sum.inl i)) ^ (s - 1 - i.val))) *
        ∏ i : Fin t, xx (e (Sum.inr i)) ^ (ferrersWords D (e (Sum.inr i))).1 *
          yy (e (Sum.inr i)) ^ (ferrersWords D (e (Sum.inr i))).2) =
      if chosen = tested then ∏ i : Fin s, (↑(unit (sel i).val)⁻¹ : R) else 0 := by
  classical
  by_cases hTested : tested.colLen 0 ≤ s
  · let coord (i : Fin t × Bool) : Fiber :=
      orderedChartFiberCoordinate K D R (e (Sum.inr i.1), i.2)
    let q : MvPolynomial (Fin t × Bool) R := unmarkedMonomial D R e
    have hq : MvPolynomial.aeval coord q =
        ∏ i : Fin t, xx (e (Sum.inr i)) ^ (ferrersWords D (e (Sum.inr i))).1 *
          yy (e (Sum.inr i)) ^ (ferrersWords D (e (Sum.inr i))).2 := by
      simp only [q, unmarkedMonomial, map_prod, map_mul, map_pow, MvPolynomial.aeval_X, coord]
    let alt : Module.Dual R Fiber := Module.Dual.baseChange R a
    let xinv := ∏ i : Fin s, inv (e (Sum.inl i))
    let schur := MvPolynomial.aeval (fun i : Fin s ↦ yy (e (Sum.inl i)))
      (TauCeti.diagramSchurPoly s R tested)
    let stair := ∏ i : Fin s, yy (e (Sum.inl i)) ^ (s - 1 - i.val)
    let beta := ∏ i : Fin s, yy (e (Sum.inl i)) ^ tested.betaNumber s i
    have hSchur := orderedChartFiberAlternate_schur_times_staircase K D hn R e a ha
      u₀ inv hInv q tested hTested
    change alt ((xinv * MvPolynomial.aeval coord q * schur) * stair) =
      alt ((xinv * MvPolynomial.aeval coord q) * beta) at hSchur
    have hDet := orderedChartFiberAlternate_betaNumberRows K D hn R rows hI a ha
      u₀ inv hInv unit hUnit idx hIdx e sel hLeft hRight chosen tested hChosen hTested hRows hPos
    rw [← hq]
    change alt (((xinv * schur) * stair) * MvPolynomial.aeval coord q) = _
    rw [show ((xinv * schur) * stair) * MvPolynomial.aeval coord q =
      ((xinv * MvPolynomial.aeval coord q * schur) * stair) by ac_rfl, hSchur, hq]
    exact hDet
  · have hne : chosen ≠ tested := fun e' ↦ hTested (e' ▸ hChosen)
    rw [TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen (Nat.lt_of_not_ge hTested),
      map_zero, mul_zero, zero_mul, zero_mul, map_zero, ite_eq_right hne]

end QtSelection.Geometry.RowPolynomials
