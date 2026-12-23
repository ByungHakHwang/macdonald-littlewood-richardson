import QtSelection.Geometry.Character.MonomialChartCoefficientPoint
import QtSelection.Geometry.Character.ReducedOrderedChartCoefficientExtension
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.MonomialFiberAction

/-!
# Coefficient extension of the actual monomial isospectral fibre

After specializing to the monomial point, the reduced ordered chart
comparison still preserves the original labelled coordinates.
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable (k : Type u) [Field k] (D : YoungDiagram)

local notation "d" => diagramFerrersIndex D
local notation "W" => ferrersWords d
local notation "C₀" => CoordinateRing k W
local notation "A₀" => reducedOrderedChartRing k d
local notation "p₀" => monomialChartPoint (K := k) k D
local notation "F₀" => monomialIsospectralFiberRing k D

local instance constantAlg : Algebra k A₀ := reducedOrderedChartConstantAlgebra k d

private theorem chartConstant_eq (a : k) :
    algebraMap C₀ A₀ (algebraMap k C₀ a) = algebraMap k A₀ a := by
  rw [reducedOrderedChart_algebraMap_eq_orderedConstant]
  change Ideal.Quotient.mk _ (orderedChartInputHom k d (algebraMap k C₀ a)) =
    Ideal.Quotient.mk _ (orderedChartPointHom k d (MvPolynomial.C a))
  have h₁ : cycleCoefficientHom k D.card W (MvPolynomial.C a) = algebraMap k C₀ a :=
    (cycleCoefficientHom k D.card W).commutes a
  have h₂ : orderedCycleCoefficientHom k D.card (MvPolynomial.C a) = (MvPolynomial.C a) :=
    (orderedCycleCoefficientHom k D.card).commutes a
  rw [← h₁, ← h₂]
  exact congrArg (Ideal.Quotient.mk (nilradical (orderedChartRing k d)))
    (orderedChartCoefficient_relation k d (MvPolynomial.C a))

local instance pointAlg : Algebra C₀ k := monomialChartPointAlgebra k D

private abbrev monomialFibreIdeal : Ideal A₀ :=
  (RingHom.ker (p₀).toRingHom).map (algebraMap C₀ A₀)

private def monomialPointQuotientEquiv : (C₀ ⧸ RingHom.ker (p₀).toRingHom) ≃ₐ[C₀] k where
  __ := (Ideal.quotientKerAlgEquivOfSurjective (monomialChartPoint_surjective k D)).toRingEquiv
  commutes' a := Ideal.quotientKerAlgEquivOfSurjective_mk (monomialChartPoint_surjective k D) a

set_option backward.isDefEq.respectTransparency false in
private def quotientToMonomialFibre : (A₀ ⧸ monomialFibreIdeal k D) ≃ₐ[k] F₀ where
  __ := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A₀ (RingHom.ker (p₀).toRingHom)).toRingEquiv.trans
    (Algebra.TensorProduct.congr (monomialPointQuotientEquiv k D) (AlgEquiv.refl : A₀ ≃ₐ[C₀] A₀)).toRingEquiv
  commutes' a := by
    change (Algebra.TensorProduct.congr (monomialPointQuotientEquiv k D)
      (AlgEquiv.refl : A₀ ≃ₐ[C₀] A₀))
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A₀ (RingHom.ker (p₀).toRingHom)
        (Ideal.Quotient.mk _ (algebraMap k A₀ a))) = a ⊗ₜ[C₀] (1 : A₀)
    rw [Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, map_one]
    change (1 : k) ⊗ₜ[C₀] (algebraMap k A₀ a) = a ⊗ₜ[C₀] (1 : A₀)
    rw [← chartConstant_eq, ← Algebra.TensorProduct.algebraMap_apply',
      Algebra.TensorProduct.algebraMap_apply]
    exact congrArg (fun b : k ↦ b ⊗ₜ[C₀] (1 : A₀))
      (((p₀).commutes a).trans (Algebra.algebraMap_self_apply a))

private theorem quotientToMonomialFibre_mk (x : A₀) :
    quotientToMonomialFibre k D (Ideal.Quotient.mk _ x) = (1 : k) ⊗ₜ[C₀] x := by
  change (Algebra.TensorProduct.congr (monomialPointQuotientEquiv k D)
    (AlgEquiv.refl : A₀ ≃ₐ[C₀] A₀))
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A₀ (RingHom.ker (p₀).toRingHom)
      (Ideal.Quotient.mk _ x)) = _
  rw [Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, map_one]
  rfl

variable [CharZero k] (K : Type u) [Field K] [CharZero K] [Algebra k K]

local notation "C₁" => CoordinateRing K W
local notation "A₁" => reducedOrderedChartRing K d
local notation "F₁" => monomialIsospectralFiberRing K D
local notation "p₁" => monomialChartPoint (K := K) K D
local notation "J₀" => monomialFibreIdeal k D
local notation "J₁" => monomialFibreIdeal K D
local notation "T" => K ⊗[k] A₀

private abbrev chartGen (k : Type u) [Field k] (Y : YoungDiagram) (v : Variable (ULift.{u} (Fin Y.card))) :
    CoordinateRing k (ferrersWords (diagramFerrersIndex Y)) :=
  Ideal.Quotient.mk (equationIdeal k (ferrersWords (diagramFerrersIndex Y))) (X v)

private theorem extendedFibreIdeal_eq (hD : 0 < D.card) :
    J₁ = ((J₀).map (Algebra.TensorProduct.includeRight : A₀ →ₐ[k] T).toRingHom).map
      (reducedOrderedChartCoefficientEquiv k d K hD).toRingHom := by
  rw [monomialFibreIdeal, monomialFibreIdeal,
    monomialChartPoint_ker_eq_span k, monomialChartPoint_ker_eq_span K]
  simp only [Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext v
  let e := reducedOrderedChartCoefficientEquiv k d K hD
  change algebraMap C₁ A₁ (chartGen K D v - algebraMap K C₁ (p₁ (chartGen K D v))) =
    e (1 ⊗ₜ[k] algebraMap C₀ A₀ (chartGen k D v - algebraMap k C₀ (p₀ (chartGen k D v))))
  rw [map_sub, map_sub, TensorProduct.tmul_sub, map_sub, chartConstant_eq, chartConstant_eq]
  have hg := reducedOrderedChartCoefficientEquiv_tmul_generator k d K hD 1 v
  change e (1 ⊗ₜ[k] algebraMap C₀ A₀ (chartGen k D v)) =
    (1 : K) • algebraMap C₁ A₁ (chartGen K D v) at hg
  rw [one_smul] at hg
  rw [hg, ← monomialChartPoint_generator_map k K D hD]
  congr 1
  let a := p₀ (chartGen k D v)
  change algebraMap K A₁ (algebraMap k K a) = e (1 ⊗ₜ[k] algebraMap k A₀ a)
  rw [← Algebra.TensorProduct.algebraMap_apply', IsScalarTower.algebraMap_apply k K T, e.commutes]

/-- The base-extended actual monomial fibre is canonically isomorphic to
the actual monomial fibre over the extended field. -/
def monomialIsospectralFiberCoefficientEquiv (hD : 0 < D.card) : K ⊗[k] F₀ ≃ₐ[K] F₁ :=
  (Algebra.TensorProduct.congr AlgEquiv.refl (quotientToMonomialFibre k D).symm).trans
    ((Algebra.TensorProduct.tensorQuotientEquiv K A₀ K J₀).trans
      ((Ideal.quotientEquivAlg _ _ (reducedOrderedChartCoefficientEquiv k d K hD)
        (extendedFibreIdeal_eq k D K hD)).trans (quotientToMonomialFibre K D)))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2700 in
/-- The fibre coefficient equivalence preserves each ordered plane coordinate. -/
theorem monomialIsospectralFiberCoefficientEquiv_coordinate (hD : 0 < D.card)
    (i : OrderedLabel.{u} D.card × Bool) :
    monomialIsospectralFiberCoefficientEquiv k D K hD
      (1 ⊗ₜ[k] monomialIsospectralFiberCoordinate k D i) =
        monomialIsospectralFiberCoordinate K D i := by
  let x := reducedOrderedChartOrderedHom k d (X i)
  have hx : quotientToMonomialFibre k D (Ideal.Quotient.mk J₀ x) =
      monomialIsospectralFiberCoordinate k D i :=
    quotientToMonomialFibre_mk k D x
  rw [← hx, monomialIsospectralFiberCoefficientEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, id_eq, AlgEquiv.symm_apply_apply]
  rw [AlgEquiv.trans_apply, Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul,
    AlgEquiv.trans_apply]
  have h := reducedOrderedChartCoefficientEquiv_tmul_ordered k d K hD 1 (X i)
  rw [one_smul, MvPolynomial.map_X] at h
  change quotientToMonomialFibre K D (Ideal.Quotient.mk J₁
      (reducedOrderedChartCoefficientEquiv k d K hD (1 ⊗ₜ[k] x))) = _
  rw [h]
  exact quotientToMonomialFibre_mk K D _

end QtSelection.Geometry.MonomialChart.Atlas
