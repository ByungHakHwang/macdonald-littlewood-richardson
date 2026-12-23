import QtSelection.Geometry.RowPolynomial.AtlasCycle
import QtSelection.Geometry.RowPolynomial.Resolvent
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiber

/-!
# Row-polynomial relations and resolvents in the actual ordered chart
-/

noncomputable section

namespace QtSelection.Geometry.RowPolynomials

open MonomialChart MonomialChart.Atlas MonomialChart.Representable QuadraticChart
open MvPolynomial (X)

universe u

variable {R : Type u} [CommRing R] {height : ℕ}

private def namedRowGenerator (rows : RowPolynomials R height) (i : ℕ) : Plane (R := R) :=
  Polynomial.aeval (X (.x : PlaneVar)) (rows.polynomial i) * X .y ^ i

private theorem namedRowGenerator_mem (rows : RowPolynomials R height) (i : ℕ) :
    namedRowGenerator rows i ∈ rows.namedIdeal := by
  let p : MvPolynomial (Fin 2) R :=
    Polynomial.aeval (X (0 : Fin 2)) (rows.polynomial i) * X 1 ^ i
  have hp : p ∈ rows.planeIdeal := by
    change planeEquiv R p ∈ rows.ideal
    have h : planeEquiv R p = rows.generator i := by
      simp only [p, map_mul, map_pow, ← Polynomial.aeval_algHom_apply,
        planeEquiv_X_zero, planeEquiv_X_one]
      rw [show (Polynomial.aeval (Polynomial.C Polynomial.X)
        (rows.polynomial i) : Polynomial (Polynomial R)) = Polynomial.C (rows.polynomial i) by
          let f : Polynomial R →ₐ[R] Polynomial (Polynomial R) := Polynomial.CAlgHom
          change Polynomial.aeval (f Polynomial.X) _ = f _
          rw [Polynomial.aeval_algHom_apply f, Polynomial.aeval_X_left, AlgHom.id_apply]]
      rw [Polynomial.C_mul_X_pow_eq_monomial, generator]
    rw [h]
    exact rows.generator_mem_ideal i
  have h := Ideal.mem_map_of_mem (namedPlaneEquiv R).toRingHom hp
  change namedPlaneEquiv R p ∈ rows.namedIdeal at h
  simpa only [namedRowGenerator, p, map_mul, map_pow, ← Polynomial.aeval_algHom_apply,
    namedPlaneEquiv_X_zero, namedPlaneEquiv_X_one] using h

private theorem eval_namedRowGenerator {B : Type*} [CommRing B] [Algebra R B]
    (f : Plane (R := R) →ₐ[R] B) (rows : RowPolynomials R height) (i : ℕ) :
    f (namedRowGenerator rows i) =
      Polynomial.aeval (f (X .x)) (rows.polynomial i) * f (X .y) ^ i := by
  rw [namedRowGenerator, map_mul f, map_pow f, ← Polynomial.aeval_algHom_apply f]

variable (K : Type u) [CommRing K] {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)
set_option quotPrecheck false
set_option hygiene false
local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Fiber" => orderedChartFiberRing K D R
set_option hygiene true

variable [Algebra K R] [Algebra (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]

local notation:max "xx" l:max => orderedChartFiberCoordinate K D R (l, false)
local notation:max "yy" l:max => orderedChartFiberCoordinate K D R (l, true)

variable (rows : RowPolynomials R height)

include hn

/-- The defining polynomial of a row vanishes on the corresponding
vertical power at each labelled point of the ordered chart algebra. -/
theorem orderedChartFiber_rowPolynomial_mul_y_eq_zero
    (hI : (homEquivChartIdeal (exponents := ferrersWords D) (IsScalarTower.toAlgHom K Chart R)).val = rows.namedIdeal)
    (l : OrderedLabel.{u} n) (i : ℕ) :
    Polynomial.aeval (R := R) (A := Fiber) (xx l) (rows.polynomial i) * yy l ^ i = 0 := by
  let p := namedRowGenerator rows i
  have hp : p ∈ rows.namedIdeal := namedRowGenerator_mem rows i
  have hp' : p ∈ (homEquivChartIdeal (exponents := ferrersWords D) (IsScalarTower.toAlgHom K Chart R)).val :=
    (congrArg (fun J : Ideal (Plane (R := R)) ↦ p ∈ J) hI).mpr hp
  let f : Plane (R := R) →ₐ[R] Fiber := orderedChartFiberLabelEval K D R l
  have hz : f p = 0 :=
    orderedChartFiberLabelEval_zero_of_mem K D R hn l hp'
  have hEval := eval_namedRowGenerator f rows i
  change f p = _ at hEval
  simpa only [f, orderedChartFiberLabelEval, MvPolynomial.aeval_X] using hEval.symm.trans hz

/-- The polynomial of the first row annihilates every horizontal coordinate
of the actual ordered chart, over any base algebra. -/
theorem orderedChartFiber_aeval_first_row_eq_zero
    (hI : (homEquivChartIdeal (exponents := ferrersWords D) (IsScalarTower.toAlgHom K Chart R)).val = rows.namedIdeal)
    (l : OrderedLabel.{u} n) :
    Polynomial.aeval (R := R) (A := Fiber) (xx l) (rows.polynomial 0) = 0 := by
  have h := orderedChartFiber_rowPolynomial_mul_y_eq_zero K D hn rows hI l 0
  rwa [pow_zero, mul_one] at h

/-- At a parameter where the first row polynomial is a unit, every selected
linear denominator is a unit in the actual ordered chart algebra. -/
theorem orderedChartFiber_isUnit_sub_horizontal
    (hI : (homEquivChartIdeal (exponents := ferrersWords D) (IsScalarTower.toAlgHom K Chart R)).val = rows.namedIdeal)
    (u₀ : R)
    (hu : IsUnit ((rows.polynomial 0).eval u₀)) (l : OrderedLabel.{u} n) :
    IsUnit (algebraMap R Fiber u₀ - xx l) := by
  obtain ⟨unit, hunit⟩ := hu
  let g := (algebraMap R Fiber).comp (Polynomial.evalRingHom u₀)
  have huA : (↑(Units.map (algebraMap R Fiber).toMonoidHom unit) : Fiber) = g (rows.polynomial 0) := by
    exact congrArg (algebraMap R Fiber) hunit
  have hRing : g.comp Polynomial.C = algebraMap R Fiber := by
    ext r
    simp [g]
  have hz : (rows.polynomial 0).eval₂ (g.comp Polynomial.C) (xx l) = 0 := by
    rw [hRing, ← Polynomial.aeval_def]
    exact orderedChartFiber_aeval_first_row_eq_zero K D hn rows hI l
  have h := RowPolynomial.eval_resolvent_mul (rows.polynomial 0) g
      (Units.map (algebraMap R Fiber).toMonoidHom unit) huA (xx l) hz
  rw [show g Polynomial.X = algebraMap R Fiber u₀ by simp [g]] at h
  exact ⟨⟨_, _, h, (mul_comm (_ : Fiber) _).trans h⟩, rfl⟩

end QtSelection.Geometry.RowPolynomials
