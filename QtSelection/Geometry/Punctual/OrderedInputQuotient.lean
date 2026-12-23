import QtSelection.Geometry.Punctual.OrderedChartQuotient

/-!
# Coefficient quotients of the two ordered input blocks
-/

noncomputable section

open scoped TensorProduct
open Algebra.TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [CommRing K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m)
variable (R : Type u) [CommRing R]
set_option quotPrecheck false
set_option hygiene false
local notation "D₀" => CoordinateRing K (ferrersWords D)
local notation "E₀" => CoordinateRing K (ferrersWords E)
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "left" => (includeLeft : A →ₐ[R] A ⊗[R] B)
local notation "right" => (includeRight : B →ₐ[R] A ⊗[R] B)
set_option hygiene true

variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]

-- Expose the commutative ring instance before forming a second tensor product.
local instance : CommRing (A ⊗[R] B) :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance

local instance (T : Type u) [CommRing T] [Algebra R T] : CommRing (T ⊗[R] (A ⊗[R] B)) :=
  @Algebra.TensorProduct.instCommRing R T (A ⊗[R] B) inferInstance inferInstance inferInstance
    inferInstance inferInstance

local instance (T : Type u) [CommRing T] [Algebra R T] : Algebra T (T ⊗[R] (A ⊗[R] B)) :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := T) («A» := T) («B» := A ⊗[R] B)

local instance (T : Type u) [CommRing T] [Algebra R T] : Algebra R (T ⊗[R] (A ⊗[R] B)) :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := T) («B» := A ⊗[R] B)

section BaseChange

variable (T : Type u) [CommRing T] [Algebra R T]
variable [Algebra (CoordinateRing K (ferrersWords D)) T]
variable [Algebra (CoordinateRing K (ferrersWords E)) T]
variable [IsScalarTower (CoordinateRing K (ferrersWords D)) R T]
variable [IsScalarTower (CoordinateRing K (ferrersWords E)) R T]

local notation "A₁" => orderedChartFiberRing K D T
local notation "B₁" => orderedChartFiberRing K E T

/-- Extending coefficients in the two ordered input blocks commutes with their product. -/
def orderedInputBaseChangeEquiv : A₁ ⊗[T] B₁ ≃ₐ[T] T ⊗[R] (A ⊗[R] B) :=
  (congr (cancelBaseChange D₀ R T T (reducedOrderedChartRing K D)).symm
    (cancelBaseChange E₀ R T T (reducedOrderedChartRing K E)).symm).trans
      ((cancelBaseChange R T T (T ⊗[R] A) B).trans (Algebra.TensorProduct.assoc R R T T A B))

/-- The input comparison on a pure tensor of ordered chart vectors. -/
@[simp]
theorem orderedInputBaseChangeEquiv_tmul (x y : T) (a : reducedOrderedChartRing K D)
    (b : reducedOrderedChartRing K E) :
    orderedInputBaseChangeEquiv K D E R T ((x ⊗ₜ[D₀] a) ⊗ₜ[T] (y ⊗ₜ[E₀] b)) =
      (y * x) ⊗ₜ[R] (((1 : R) ⊗ₜ[D₀] a) ⊗ₜ[R] ((1 : R) ⊗ₜ[E₀] b)) := by
  simp [orderedInputBaseChangeEquiv, TensorProduct.smul_tmul', smul_eq_mul]

end BaseChange

variable (I : Ideal R)

local notation "T" => R ⧸ I
local notation "A₁" => orderedChartFiberRing K D T
local notation "B₁" => orderedChartFiberRing K E T
local notation "Q" => Ideal.Quotient.mk (I.map (algebraMap R (A ⊗[R] B)))
local notation "left₁" => (includeLeft : A₁ →ₐ[T] A₁ ⊗[T] B₁)
local notation "right₁" => (includeRight : B₁ →ₐ[T] A₁ ⊗[T] B₁)

/-- The ordered input algebra over a quotient is the quotient of the base
ordered input algebra by the extended coefficient ideal. -/
def orderedInputQuotientEquiv : A₁ ⊗[T] B₁ ≃ₐ[R] (A ⊗[R] B) ⧸ I.map (algebraMap R (A ⊗[R] B)) := by
  let e := Algebra.TensorProduct.lid R (A ⊗[R] B)
  have hI : I.map (algebraMap R (A ⊗[R] B)) =
      (I.map (algebraMap R (R ⊗[R] (A ⊗[R] B)))).map e.toRingHom := by
    rw [Ideal.map_map]
    exact congrArg (fun f : R →+* A ⊗[R] B ↦ I.map f) (AlgHom.comp_algebraMap e.toAlgHom).symm
  exact ((orderedInputBaseChangeEquiv K D E R T).restrictScalars R).trans
    ((quotientTensorEquiv (R := R) R (A ⊗[R] B) R I).trans (Ideal.quotientEquivAlg _ _ e hI))

/-- The quotient comparison respects the coordinates from the first input. -/
@[simp]
theorem orderedInputQuotientEquiv_left_coordinate (i : OrderedLabel.{u} n × Bool) :
    orderedInputQuotientEquiv K D E R I (left₁ (orderedChartFiberCoordinate K D T i)) =
      Q (left (orderedChartFiberCoordinate K D R i)) := by
  simp [orderedInputQuotientEquiv, orderedChartFiberCoordinate, includeLeft_apply, includeRight_apply,
    one_def]
  rw [← map_one (Ideal.Quotient.mk I), quotientTensorEquiv_apply_tmul,
    Ideal.quotientEquivAlg_mk, Algebra.TensorProduct.lid_tmul, one_smul]

/-- The quotient comparison respects the coordinates from the second input. -/
@[simp]
theorem orderedInputQuotientEquiv_right_coordinate (i : OrderedLabel.{u} m × Bool) :
    orderedInputQuotientEquiv K D E R I (right₁ (orderedChartFiberCoordinate K E T i)) =
      Q (right (orderedChartFiberCoordinate K E R i)) := by
  simp [orderedInputQuotientEquiv, orderedChartFiberCoordinate, includeRight_apply, one_def]
  rw [← map_one (Ideal.Quotient.mk I), quotientTensorEquiv_apply_tmul,
    Ideal.quotientEquivAlg_mk, Algebra.TensorProduct.lid_tmul, one_smul]

end QtSelection.Geometry.MonomialChart.Atlas
