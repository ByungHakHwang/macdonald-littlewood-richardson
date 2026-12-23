import QtSelection.Geometry.Punctual.LocalizedDisjointSignKernel
import QtSelection.Geometry.Punctual.OrderedChartSignFrame

/-!
# The tensor determinant functional after coefficient localization
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u


variable (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable (M : Submonoid R)

local notation "D₀" => CoordinateRing K (ferrersWords D)
local notation "E₀" => CoordinateRing K (ferrersWords E)
local notation "Dred" => reducedOrderedChartRing K D
local notation "Ered" => reducedOrderedChartRing K E
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "U" => A ⊗[R] B
local notation "T" => Localization M
local notation "A₁" => orderedChartFiberRing K D T
local notation "B₁" => orderedChartFiberRing K E T
local notation "U₁" => A₁ ⊗[T] B₁

local instance matchingSignLocInputRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance matchingSignLocInputAlgebra : Algebra R U :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)
local instance matchingSignLocOutputRing : CommRing U₁ :=
  @Algebra.TensorProduct.instCommRing T A₁ B₁ inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance matchingSignLocOutputAlgebra : Algebra T U₁ :=
  Algebra.TensorProduct.leftAlgebra (R := T) (S := T) («A» := A₁) («B» := B₁)
local instance matchingSignLocTensorRing : CommRing (T ⊗[R] U) :=
  @Algebra.TensorProduct.instCommRing R T U inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance matchingSignLocTensorLocalAlgebra : Algebra T (T ⊗[R] U) :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := T) («A» := T) («B» := U)
local instance matchingSignLocTensorBaseAlgebra : Algebra R (T ⊗[R] U) :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := T) («B» := U)

/-- Restricting the tensor determinant functional to a localization agrees with
extending each input determinant functional to that coefficient ring. -/
theorem orderedInputLocalizedProjection_tensorAlternates
    (a : Dred →ₗ[D₀] D₀) (b : Ered →ₗ[E₀] E₀) :
    orderedInputLocalizedProjection K D E R M
          (SignIdeal.tensorProjection (Module.Dual.baseChange R a) (Module.Dual.baseChange R b)) =
      SignIdeal.tensorProjection (Module.Dual.baseChange T a) (Module.Dual.baseChange T b) := by
  let p := SignIdeal.tensorProjection (Module.Dual.baseChange R a) (Module.Dual.baseChange R b)
  let f : U₁ →ₗ[T] T := orderedInputLocalizedProjection K D E R M p
  let g : U₁ →ₗ[T] T := SignIdeal.tensorProjection (Module.Dual.baseChange T a) (Module.Dual.baseChange T b)
  change f = g
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
    | tmul s x =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
      | tmul t y =>
        simp only [f, g, p, orderedInputLocalizedProjection, LinearMap.comp_apply,
          AlgEquiv.toLinearMap_apply, orderedInputBaseChangeEquiv_tmul,
          SignIdeal.baseChangeProjection_tmul, SignIdeal.tensorProjection_tmul,
          Module.Dual.baseChange_apply_tmul, Algebra.smul_def, mul_one, map_mul,
          ← IsScalarTower.algebraMap_apply D₀ R T, ← IsScalarTower.algebraMap_apply E₀ R T]
        ac_rfl

/-- Hence the projected matching ideal itself extends without a change of frame. -/
theorem orderedChartProjectedMatchingIdeal_map_localization_tensorAlternates
    (a : Dred →ₗ[D₀] D₀) (b : Ered →ₗ[E₀] E₀) :
    (SignIdeal.projectedIdeal (R := R) («A» := U)
      (SignIdeal.tensorProjection (Module.Dual.baseChange R a) (Module.Dual.baseChange R b))
      (orderedChartMatchingIdeal K D E L R)).map (algebraMap R T) =
    SignIdeal.projectedIdeal (R := T) («A» := U₁)
      (SignIdeal.tensorProjection (Module.Dual.baseChange T a) (Module.Dual.baseChange T b))
      (orderedChartMatchingIdeal K D E L T) := by
  rw [orderedChartProjectedMatchingIdeal_map_localization,
    orderedInputLocalizedProjection_tensorAlternates]

end QtSelection.Geometry.MonomialChart.Atlas
