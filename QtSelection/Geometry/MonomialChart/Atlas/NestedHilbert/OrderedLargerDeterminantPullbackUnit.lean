import QtSelection.Geometry.AffineFamily.SmallerChartDeterminantDualFunctional
import QtSelection.Geometry.Canonical.TildeAffinePullbackAlgebraUnit
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedChartCanonicalPushforward

/-!
# The actual pullback unit of the larger determinant on a nested chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily Canonical QuadraticChart Representable

universe u

set_option quotPrecheck false
set_option maxHeartbeats 1700000

variable (K : Type u) [Field K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))

local notation "C" => CoordinateRing K (ferrersWords E)
local notation "R" => nestedChartRing K D E
local notation "j" => nestedChartToGlobal K D E (Nat.succ_pos k) (Nat.succ_pos (k + 1))
local notation "p" => Spec.map (CommRingCat.ofHom (AlgHom.id K R).toRingHom) ≫ j
local notation "F₀" => largerFerrersUniversalFamily K k E
local notation "F" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1)
  ((p) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
local notation "β" => Spec.map (CommRingCat.ofHom (nestedChartLargerCoeffHom K k D E).toRingHom)
local notation "V" => ⋀[C]^((k + 1) + 1) (MvPolynomial PlaneVar C ⧸ (F₀).ideal)
local notation "W" => ⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (F).ideal)
local notation "H₀" => ModuleCat.of C (Module.Dual C (V))
local notation "H" => ModuleCat.of R (Module.Dual R (W))

local instance largerDeterminantPullbackUnitAlgebra : Algebra C R :=
  (nestedChartLargerCoeffHom K k D E).toRingHom.toAlgebra

local notation "h" => (nestedChartSecondFamily_eq_baseChange K k D E).symm
local notation "d" => containmentSmallerChartCoefficientDualEquiv (F) (F₀) (h)

/-- The larger Ferrers determinant pullback sends the native unit
section to the coefficient extension of its determinant functional. -/
theorem nestedChartLargerDeterminantPullbackIso_hom_top_unit (l : H₀) :
    (nestedChartLargerDeterminantPullbackIso K k D E).hom.app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction (β)).unit.app
        (largerFerrersDeterminantDualSheaf K k E)).app ⊤
        (tilde.toOpen («R» := CommRingCat.of C) H₀ ⊤ l)) =
    tilde.toOpen («R» := CommRingCat.of R) H ⊤ ((d) ((1 : R) ⊗ₜ[C] l)) :=
  tildePullbackAffineIso_hom_top_algebraUnit C R H₀ H (d).toModuleIso l

/-- In those coordinates the extended functional evaluates on every
transported exterior vector by the larger Ferrers coefficient map. -/
theorem nestedChartLargerDeterminantCoefficientDual_eval (l : H₀) (z : V) :
    (d) ((1 : R) ⊗ₜ[C] l)
      (containmentSmallerChartDeterminantEquiv (F₀) (F) (h) ((1 : R) ⊗ₜ[C] z)) =
      nestedChartLargerCoeffHom K k D E (l z) := by
  have eq := containmentSmallerChartCoefficientDualEquiv_eval_tmul (F₀) (F) (h) 1 1 l z
  simp only [one_mul] at eq
  exact eq.trans (show algebraMap C R (l z) = nestedChartLargerCoeffHom K k D E (l z) from rfl)

/-- Both determinant coordinates evaluate the same polynomial wedge,
with coefficients carried by the larger Ferrers map. -/
theorem nestedChartLargerDeterminantCoefficientDual_eval_polynomial
    (l : H₀) (v : Fin ((k + 1) + 1) → Plane («R» := K)) :
    (d) ((1 : R) ⊗ₜ[C] l)
      (exteriorPower.ιMulti R ((k + 1) + 1) (fun i ↦ Ideal.Quotient.mk (F).ideal
        (MvPolynomial.map (algebraMap K R) (v i)))) =
    nestedChartLargerCoeffHom K k D E
      (l (exteriorPower.ιMulti C ((k + 1) + 1) (fun i ↦ Ideal.Quotient.mk (F₀).ideal
        (MvPolynomial.map (algebraMap K C) (v i))))) := by
  let z (i : Fin ((k + 1) + 1)) := Ideal.Quotient.mk (F₀).ideal (MvPolynomial.map (algebraMap K C) (v i))
  let w (i : Fin ((k + 1) + 1)) := Ideal.Quotient.mk (F).ideal (MvPolynomial.map (algebraMap K R) (v i))
  let q := containmentSmallerChartQuotientCoefficientMap (F₀) (F) (h)
  have hq (i : Fin ((k + 1) + 1)) : q (z i) = w i := by
    change (Ideal.quotientEquivAlgOfEq R (congrArg AffineFamily.ideal (h)))
      (familyQuotientCoefficientMap (T := R) (F₀) (z i)) = w i
    rw [show z i = Ideal.Quotient.mk (F₀).ideal (MvPolynomial.map (algebraMap K C) (v i)) from rfl,
      familyQuotientCoefficientMap_mk, Ideal.quotientEquivAlgOfEq_mk]
    change Ideal.Quotient.mk (F).ideal
      (MvPolynomial.map (algebraMap C R) (MvPolynomial.map (algebraMap K C) (v i))) = w i
    have he : (algebraMap C R).comp (algebraMap K C) = algebraMap K R :=
      RingHom.ext (nestedChartLargerCoeffHom K k D E).commutes
    rw [MvPolynomial.map_map, he]
  have hz : containmentSmallerChartDeterminantEquiv (F₀) (F) (h)
      ((1 : R) ⊗ₜ[C] exteriorPower.ιMulti C ((k + 1) + 1) z) = exteriorPower.ιMulti R ((k + 1) + 1) w := by
    rw [containmentSmallerChartDeterminantEquiv_tmul_one, QtSelection.Algebra.exteriorCoefficientMap_ιMulti]
    exact congrArg (exteriorPower.ιMulti R ((k + 1) + 1)) (funext hq)
  exact (congrArg ((d) ((1 : R) ⊗ₜ[C] l)) hz).symm.trans
    (nestedChartLargerDeterminantCoefficientDual_eval K k D E l (exteriorPower.ιMulti C ((k + 1) + 1) z))

end QtSelection.Geometry.MonomialChart.Atlas
