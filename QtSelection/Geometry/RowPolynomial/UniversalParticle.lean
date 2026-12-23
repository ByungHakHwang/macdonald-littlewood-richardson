import QtSelection.Geometry.RowPolynomial.ParticleBaseChange
import QtSelection.Geometry.RowPolynomial.UniversalSquarefree

/-!
# Particle divisibility on the universal row chart

The algebraic closure of the fraction field of the row-factor parameter
ring has distinct first-row roots. The monic polynomial identity descends
to the universal row chart provided the ordered chart algebra is flat.
-/

open scoped Polynomial

universe u

noncomputable section

namespace QtSelection.Geometry.RowPolynomials

open MonomialChart MonomialChart.Atlas MonomialChart.Representable

variable (k : Type u) [Field k] [CharZero k] {height n : ℕ} (deg : Fin height → ℕ)
variable (D : FerrersIndex.{u} n)

local notation "R" => RowFactorCoefficientRing k deg
local notation "ChartRing" => CoordinateRing k (ferrersWords D)
local notation "OrderedRing" => orderedChartFiberRing k D R
variable [Algebra (CoordinateRing k (ferrersWords D)) (RowFactorCoefficientRing k deg)]
variable [IsScalarTower k (CoordinateRing k (ferrersWords D)) (RowFactorCoefficientRing k deg)]

/-- Under flatness, the particle polynomial identity holds over the universal
coefficient ring of the adjacent factors. -/
theorem universalRows_particleDivisibility_of_flat [Module.Flat R OrderedRing]
    (hn : 0 < n)
    (hI : (homEquivChartIdeal (IsScalarTower.toAlgHom k ChartRing R)).val =
      (universalRows k deg).namedIdeal)
    {m : ℕ} (label : Fin m ↪ OrderedLabel.{u} n) (μ : YoungDiagram) :
    (∏ i : Fin m, (Polynomial.X -
      Polynomial.C (orderedChartFiberCoordinate k D R (label i, false)))) ∣
      Polynomial.C (MvPolynomial.aeval
        (fun i ↦ orderedChartFiberCoordinate k D R (label i, true))
        (TauCeti.diagramSchurPoly m R μ)) *
        ∏ i : Fin m, ((universalRows k deg).polynomial (μ.betaNumber m i.val)).map
          (algebraMap R OrderedRing) := by
  let F := FractionRing R
  let K := AlgebraicClosure F
  let hTower : IsScalarTower k ChartRing F := IsScalarTower.of_algebraMap_eq fun a ↦ by
    calc
      algebraMap k F a = algebraMap R F (algebraMap k R a) :=
        IsScalarTower.algebraMap_apply k R F a
      _ = algebraMap R F (algebraMap ChartRing R (algebraMap k ChartRing a)) :=
        congrArg (algebraMap R F) (IsScalarTower.algebraMap_apply k ChartRing R a)
      _ = _ := (IsScalarTower.algebraMap_apply ChartRing R F _).symm
  let hTowerK : IsScalarTower k ChartRing K := IsScalarTower.of_algebraMap_eq fun a ↦ by
    calc
      algebraMap k K a = algebraMap F K (algebraMap k F a) :=
        IsScalarTower.algebraMap_apply k F K a
      _ = algebraMap F K (algebraMap ChartRing F (algebraMap k ChartRing a)) :=
        congrArg (algebraMap F K) (IsScalarTower.algebraMap_apply k ChartRing F a)
      _ = _ := (IsScalarTower.algebraMap_apply ChartRing F K _).symm
  have hi : Function.Injective (algebraMap R K) := by
    rw [IsScalarTower.algebraMap_eq R F K]
    exact (algebraMap F K).injective.comp (IsFractionRing.injective R F)
  exact orderedChartFiber_dvd_particleNumerator_of_flat_of_squarefree_extension k R K D hi
    (universalRows k deg) hn hI (universalRows_first_row_separable_map deg k _ hi).squarefree label μ

end QtSelection.Geometry.RowPolynomials
