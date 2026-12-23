import QtSelection.Geometry.Canonical.TopExteriorCoordinateCoefficient
import QtSelection.Geometry.Character.OrderedChartDeterminantDual
import QtSelection.Geometry.Character.OrderedChartDeterminantAlternateOverlap
import QtSelection.Geometry.AffineFamily.ResidualKernelTensor

/-!
# Coefficient extension of the intrinsic ordered determinant functional
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Canonical MonomialChart MonomialChart.Atlas MonomialChart.Representable QuadraticChart
  QtSelection.Algebra AffineFamily

universe u

set_option quotPrecheck false

set_option hygiene false
local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Ord" => reducedOrderedChartRing K D
local notation "f" => IsScalarTower.toAlgHom K Chart T
local notation "I" => orderedChartTautologicalIdeal K D
local notation "J" => (homEquivChartIdeal (f)).val
set_option hygiene true

variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n)
  (T : Type u) [CommRing T] [Algebra K T]
  [Algebra (CoordinateRing K (ferrersWords D)) T] [IsScalarTower K (CoordinateRing K (ferrersWords D)) T]

private abbrev universalTautological : AffineFamily PlaneVar Chart n :=
  chartAffineFamily (AlgHom.id K Chart) (by simp)

private theorem tautologicalCoefficientIdeal_eq (hn : 0 < n) :
    ((universalTautological K D).baseChange (algebraMap Chart T)).ideal = J := by
  obtain ⟨i, hi⟩ := ferrersWords_hasOne hn D
  exact congrArg AffineFamily.ideal (chartAffineFamily_eq_baseChange (f) (by simp) hi).symm

variable (hn : 0 < n)

/-- The coefficient map to the smaller quotient in its native Ferrers frame. -/
def orderedChartTautologicalCoefficientMap : (Plane (R := Chart) ⧸ I) →ₗ[Chart] (Plane (R := T) ⧸ J) :=
  let H := tautologicalCoefficientIdeal_eq K D T hn
  let e := Ideal.quotientEquivAlgOfEq T H
  (e.toLinearMap.restrictScalars Chart).comp (familyQuotientCoefficientMap (T := T) (universalTautological K D))

private theorem orderedChartTautologicalCoefficientMap_basis (i : OrderedLabel.{u} n) :
    orderedChartTautologicalCoefficientMap K D T hn (orderedChartTautologicalBasis K D i) =
      (homEquivChartIdeal (f)).basis i := by
  let F := universalTautological K D
  let e := Ideal.quotientEquivAlgOfEq T (tautologicalCoefficientIdeal_eq K D T hn)
  let p : Plane (R := Chart) := word (ferrersWords D i)
  simp only [orderedChartTautologicalBasis, ChartIdeal.basis_apply]
  change e (familyQuotientCoefficientMap (T := T) F (Ideal.Quotient.mk F.ideal p)) = _
  have hp := familyQuotientCoefficientMap_mk (T := T) F p
  refine (congrArg e hp).trans ?_
  change Ideal.quotientEquivAlgOfEq T (tautologicalCoefficientIdeal_eq K D T hn)
    (Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap Chart T) p)) = _
  simp only [Ideal.quotientEquivAlgOfEq_mk, p, word, map_mul, map_pow, MvPolynomial.map_X]

variable [Algebra ℚ K] [IsAlgClosed K]

/-- The intrinsic alternating functional in the common coefficient ring
extends the actual determinant-valued functional of the ordered chart. -/
theorem orderedChartDeterminantAlternateInFrame_coefficient
    (a : Ord →ₗ[Chart] Chart)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D)
    (x : Ord) :
    orderedChartDeterminantAlternateInFrame K D T a ((1 : T) ⊗ₜ[Chart] x) =
      exteriorCoefficientMap (A := T) n (orderedChartTautologicalCoefficientMap K D T hn)
        (reducedOrderedChartDeterminantAlternate K D hn x) := by
  let b := (orderedChartTautologicalBasis K D).reindex Equiv.ulift
  let c := (homEquivChartIdeal (f)).basis.reindex Equiv.ulift
  let e := topExteriorCoordinate b
  let E := topExteriorCoordinate c
  let q := orderedChartTautologicalQuotientAlgHom K D hn
  let θ := reducedOrderedChartDeterminantAlternate K D hn
  have hθ : e (θ x) = a x := by
    obtain ⟨p, rfl⟩ := orderedChartTautologicalQuotient_surjective K D hn x
    change e (θ (q p)) = a (q p)
    have h₁ : θ (q p) = orderedChartDeterminantAlternate K D p :=
      DFunLike.congr_fun (reducedOrderedChartDeterminantAlternate_comp K D hn) p
    rw [h₁]
    change e (e.symm (orderedChartAlternate K D p)) = a (q p)
    rw [LinearEquiv.apply_symm_apply]
    exact (DFunLike.congr_fun ha p).symm
  have hBasis (i : Fin n) : orderedChartTautologicalCoefficientMap K D T hn (b i) = c i := by
    simp only [b, c, Module.Basis.reindex_apply]
    exact orderedChartTautologicalCoefficientMap_basis K D T hn (Equiv.ulift.symm i)
  apply E.injective
  have hL : E (orderedChartDeterminantAlternateInFrame K D T a ((1 : T) ⊗ₜ[Chart] x)) =
      algebraMap Chart T (a x) := by
    change E (E.symm (Module.Dual.baseChange T a ((1 : T) ⊗ₜ[Chart] x))) = _
    rw [LinearEquiv.apply_symm_apply, Module.Dual.baseChange_apply_tmul, Algebra.smul_def, mul_one]
  exact hL.trans ((congrArg (algebraMap Chart T) hθ).symm.trans
    (topExteriorCoordinate_coefficient b c (orderedChartTautologicalCoefficientMap K D T hn) hBasis (θ x)).symm)

end QtSelection.Geometry.Character
