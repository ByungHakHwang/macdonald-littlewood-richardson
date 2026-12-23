import QtSelection.Algebra.TensorProductSemiconj
import QtSelection.Geometry.Character.MonomialAxisLocalQuotient
import QtSelection.Geometry.Character.HaimanAxisKoszulModuleRelabel
import QtSelection.Geometry.Character.KoszulTensorComparison

/-!
# Specializing the local ordered-axis complex to the monomial fibre
-/

noncomputable section


open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable Koszul

private abbrev algebraOfComp {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] : Algebra R T :=
  ((algebraMap S T).comp (algebraMap R S)).toAlgebra

private abbrev tensorIncludeLeft (R S T : Type) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] : S →+* (S ⊗[R] T) := algebraMap S (S ⊗[R] T)

variable (K : Type) [Field K] (μ : YoungDiagram)

private abbrev labels (n : ℕ) : Type := OrderedLabel.{0} n
local notation "L" => labels μ.card
local notation "A" => monomialChartLocalRing K μ
local notation "B" => monomialOrderedLocalRing K μ
local notation "F" => monomialIsospectralFiberRing K μ
local notation "E" => (B ⊗[A] K)

local instance : Algebra A K := monomialChartLocalPointAlgebra K μ
local instance : Algebra A F := @algebraOfComp A K F _ _ _ _ _
local instance : @IsScalarTower A K F
    (monomialChartLocalPointAlgebra K μ).toSMul
    (inferInstance : Algebra K F).toSMul
    (@algebraOfComp A K F _ _ _ _ _).toSMul :=
  @IsScalarTower.of_algebraMap_eq A K F _ _ _ _ _ _ fun _ ↦ rfl
local instance : MonoidalCategory (ModuleCat A) := @ModuleCat.monoidalCategory A _

local notation "W" => ModuleCat.of A K
local notation "res" => ModuleCat.restrictScalars (R := A) (S := K) (monomialChartLocalPoint K μ)
local notation "c" => ComplexShape.down ℕ
local notation "a" => monomialAxisLocalEquations K μ
local notation "b" => monomialAxisKoszulEquations K μ

/-- The base-changed ordered coefficient algebra with the tensor factors in
Koszul resolution order. -/
def monomialAxisLocalBaseChangeRingEquiv : E ≃ₐ[A] F :=
  (Algebra.TensorProduct.comm A B K).trans ((monomialOrderedLocalFiberEquiv K μ).restrictScalars A)

private theorem baseChangeRingEquiv_equations (axis : Bool) :
    monomialAxisLocalBaseChangeRingEquiv K μ ∘ (tensorIncludeLeft A B K ∘ (a axis)) = (b axis) := by
  funext i
  exact monomialOrderedLocalFiberEquiv_coordinate K μ (ULift.up i, axis)

private theorem baseChangeRingEquiv_relabel (σ : Equiv.Perm L) : Function.Semiconj
    (monomialAxisLocalBaseChangeRingEquiv K μ) (scalarBaseChangeRelabel A K (monomialOrderedLocalRelabel K μ σ))
    ((monomialAxisKoszulFiberRelabel K μ σ).restrictScalars A) := by
  refine Algebra.semiconj_of_tmul _ _ ((monomialAxisKoszulFiberRelabel K μ σ).restrictScalars A) fun u v ↦ ?_
  exact monomialOrderedLocalFiberEquiv_relabel K μ σ (v ⊗ₜ[A] u)

/-- The tensor complex of the axis resolution is the actual monomial fibre complex. -/
def monomialAxisLocalTensorComplexIso (axis : Bool) :
    scalarTensorComplex A (a axis) W ≅ ((res).mapHomologicalComplex c).obj
      (monomialAxisKoszulComplex K μ axis).toChainComplex :=
  scalarTensorComplexComparison A K (a axis) (b axis) (monomialAxisLocalBaseChangeRingEquiv K μ)
    (baseChangeRingEquiv_equations K μ axis) (monomialAxisKoszulModuleComplexIso K μ axis)

/-- The actual monomial fibre comparison equipped with its label equivariance. -/
def monomialAxisLocalTensorComparisonAtLabel (hμ : 0 < μ.card) (axis : Bool) (σ : Equiv.Perm L) :=
  scalarTensorComplexComparisonWithRelabel A K (a axis) (b axis)
    (monomialAxisLocalBaseChangeRingEquiv K μ) (baseChangeRingEquiv_equations K μ axis)
    (monomialAxisKoszulModuleComplexIso K μ axis) σ
    (monomialOrderedLocalRelabel K μ σ) (monomialAxisKoszulFiberRelabel K μ σ)
    (monomialAxisLocalEquations_relabel K μ axis σ) (monomialAxisKoszulFiberRelabel_equations K μ axis σ)
    (baseChangeRingEquiv_relabel K μ σ) (monomialAxisKoszulAction K μ hμ 1 1 axis σ).toChainMap
    (monomialAxisKoszulModuleComplexIso_relabel K μ hμ axis σ)

end QtSelection.Geometry.Character
