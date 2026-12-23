import QtSelection.Geometry.Column.Coinvariant
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberCycle

/-!
# The isospectral fibre over a single column

The column equations and the cycle equations give a quotient of the ordinary
coinvariant algebra.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart MvPolynomial

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)
set_option quotPrecheck false
set_option hygiene false
local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "FiberRing" => orderedChartFiberRing S D K
local notation "P" => pointOfHom (IsScalarTower.toAlgHom S ChartRing K)
local notation "ColumnIdeal" => Subtype.val (homEquivChartIdeal (IsScalarTower.toAlgHom S ChartRing K))
local notation "orderedY" => fun i ↦ orderedChartFiberCoordinate S D K (i, true)
set_option hygiene true

variable (K : Type u) [Field K] [Algebra (CoordinateRing S (ferrersWords D)) K]
  [Algebra S K] [IsScalarTower S (CoordinateRing S (ferrersWords D)) K]

/-- The horizontal coordinate of every label of a one-column fibre is its centre. -/
theorem orderedChartFiber_column_x (hn : 0 < n) (z : K)
    (hx : X PlaneVar.x - C z ∈ ColumnIdeal) (i : OrderedLabel.{u} n) :
    orderedChartFiberCoordinate S D K (i, false) = algebraMap K FiberRing z := by
  apply sub_eq_zero.mp
  simpa only [map_sub, orderedChartFiberLabelEval, aeval_X, aeval_C] using
    orderedChartFiberLabelEval_zero_of_mem S D K hn i hx

private theorem orderedChartFiber_column_yProd
    (hy : X PlaneVar.y ^ n ∈ ColumnIdeal) :
    (∏ i : OrderedLabel.{u} n, (Polynomial.X - Polynomial.C (orderedY i))) =
      Polynomial.X ^ n := by
  change (P).toOperators.evaluate (X PlaneVar.y ^ n) = 0 at hy
  have hPow : (P).toOperators.y ^ n = 0 := by simpa only [map_pow, Operators.evaluate_y] using hy
  have hY : (P).y ^ n = 0 := by
    apply Matrix.toLinAlgEquiv'.injective
    change Matrix.toLinAlgEquiv' (P).y ^ n = 0 at hPow
    simpa only [map_pow, map_zero] using hPow
  have hChar : (P).y.charpoly = Polynomial.X ^ n := by
    have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent (M := (P).y) ⟨n, hY⟩
    exact sub_eq_zero.mp (by simpa using h.eq_zero)
  rw [orderedChartFiber_yPolynomial, hChar, Polynomial.map_pow, Polynomial.map_X]

private theorem aeval_orderedY_surjective (hn : 0 < n) (z : K)
    (hx : X PlaneVar.x - C z ∈ ColumnIdeal) :
    Function.Surjective (aeval (R := K) orderedY) := by
  let lift : MvPolynomial (OrderedLabel.{u} n × Bool) K →ₐ[K]
      MvPolynomial (OrderedLabel.{u} n) K := aeval (fun v ↦ if v.2 then X v.1 else C z)
  have h : (aeval (R := K) orderedY).comp lift = orderedChartFiberEval S D K := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, b⟩
    cases b <;> simp [lift, orderedChartFiberEval, orderedChartFiber_column_x S D K hn z hx]
  intro a
  obtain ⟨p, hp⟩ := orderedChartFiberEval_surjective S D K a
  exact ⟨lift p, (DFunLike.congr_fun h p).trans hp⟩

open QtSelection.Geometry.Column

/-- The actual one-column isospectral fibre is a quotient of the coinvariant algebra. -/
def columnFiberCoinvariantMap (hy : X PlaneVar.y ^ n ∈ ColumnIdeal) :
    Coinvariant K n →ₐ[K] FiberRing :=
  coinvariantLiftOfEquiv K n Equiv.ulift.symm orderedY
    (aeval_esymm_eq_zero_of_prod_X_sub_C_eq_pow K orderedY (by simp)
      (orderedChartFiber_column_yProd S D K hy))

theorem columnFiberCoinvariantMap_surjective (hn : 0 < n) (z : K)
    (hx : X PlaneVar.x - C z ∈ ColumnIdeal) (hy : X PlaneVar.y ^ n ∈ ColumnIdeal) :
    Function.Surjective (columnFiberCoinvariantMap S D K hy) :=
  coinvariantLiftOfEquiv_surjective K n Equiv.ulift.symm orderedY _
    (aeval_orderedY_surjective S D K hn z hx)

end QtSelection.Geometry.MonomialChart.Atlas
