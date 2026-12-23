import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Smooth.StandardSmooth
import QtSelection.Geometry.QuadraticChart

/-!
# The chart of the union graph for two points

On the output chart with basis `1, x`, write the tautological relations as
`x² = a*x + b` and `y = c*x + d`. The equations for the graph of two
input points in this chart are
`a = x₁ + x₂`, `b = -x₁*x₂`, and `yᵢ = c*xᵢ + d`.

This file works with the affine coordinate rings of these equations. It proves
the polynomial presentation and that localizing at the distinct-`x` locus gives
the same kernel in the ambient ring.
-/

open MvPolynomial

noncomputable section

namespace QtSelection.Geometry.TwoPointChart

/-- Coordinates on the product of the two point factors and the output chart. -/
inductive AmbientVar
  | x₁ | x₂ | y₁ | y₂ | a | b | c | d
  deriving DecidableEq

/-- Free coordinates in the graph chart. -/
inductive ChartVar
  | x₁ | x₂ | c | d
  deriving DecidableEq

instance : Fintype ChartVar where
  elems := {.x₁, .x₂, .c, .d}
  complete i := by cases i <;> simp

/-- The four equations defining the chart. -/
inductive Equation
  | xSum | xProduct | leftY | rightY
  deriving DecidableEq

instance : Fintype Equation where
  elems := {.xSum, .xProduct, .leftY, .rightY}
  complete i := by cases i <;> simp

variable (R : Type*) [CommRing R]

abbrev Ambient := MvPolynomial AmbientVar R

abbrev Coordinates := MvPolynomial ChartVar R

/-- Generators of the equation ideal, with the leading coordinates `a,b,y₁,y₂`. -/
def equation : Equation → Ambient R
  | .xSum => X .a - (X .x₁ + X .x₂)
  | .xProduct => X .b + X .x₁ * X .x₂
  | .leftY => X .y₁ - (X .c * X .x₁ + X .d)
  | .rightY => X .y₂ - (X .c * X .x₂ + X .d)

/-- The equation ideal in the ambient ring. -/
def graphIdeal : Ideal (Ambient R) :=
  Ideal.span (Set.range (equation R))

/-- Substitute the free coordinates into the ambient coordinates. -/
def coordinate : AmbientVar → Coordinates R
  | .x₁ => X .x₁
  | .x₂ => X .x₂
  | .y₁ => X .c * X .x₁ + X .d
  | .y₂ => X .c * X .x₂ + X .d
  | .a => X .x₁ + X .x₂
  | .b => -(X .x₁ * X .x₂)
  | .c => X .c
  | .d => X .d

/-- Pullback of ambient polynomials to the parameter space. -/
def chartMap : Ambient R →ₐ[R] Coordinates R := aeval (coordinate R)

@[simp] theorem chartMap_X (v : AmbientVar) : chartMap R (X v) = coordinate R v := by
  simp [chartMap]

@[simp] theorem chartMap_equation (i : Equation) : chartMap R (equation R i) = 0 := by
  cases i <;> simp [equation, coordinate]

theorem equation_mem_graphIdeal (i : Equation) : equation R i ∈ graphIdeal R :=
  Ideal.subset_span ⟨i, rfl⟩

theorem graphIdeal_le_ker : graphIdeal R ≤ RingHom.ker (chartMap R).toRingHom := by
  rw [graphIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact RingHom.mem_ker.mpr (chartMap_equation R i)

private def quotientMap : Ambient R →ₐ[R] Ambient R ⧸ graphIdeal R :=
  Ideal.Quotient.mkₐ R (graphIdeal R)

private def fromQuotient : (Ambient R ⧸ graphIdeal R) →ₐ[R] Coordinates R :=
  Ideal.Quotient.liftₐ (graphIdeal R) (chartMap R) (graphIdeal_le_ker R)

private theorem fromQuotient_mk (f : Ambient R) :
    fromQuotient R (quotientMap R f) = chartMap R f := rfl

private def freeVariable : ChartVar → AmbientVar
  | .x₁ => .x₁
  | .x₂ => .x₂
  | .c => .c
  | .d => .d

private def toQuotient : Coordinates R →ₐ[R] Ambient R ⧸ graphIdeal R :=
  aeval fun i => quotientMap R (X (freeVariable i))

private theorem toQuotient_X (i : ChartVar) :
    toQuotient R (X i) = quotientMap R (X (freeVariable i)) := by
  simp [toQuotient]

private theorem fromQuotient_comp_toQuotient :
    (fromQuotient R).comp (toQuotient R) = AlgHom.id R (Coordinates R) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, toQuotient_X, fromQuotient_mk, chartMap_X]
  cases i <;> rfl

private theorem toQuotient_comp_fromQuotient :
    (toQuotient R).comp (fromQuotient R) = AlgHom.id R (Ambient R ⧸ graphIdeal R) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change toQuotient R (fromQuotient R (quotientMap R (X i))) = quotientMap R (X i)
  rw [fromQuotient_mk, chartMap_X]
  cases i with
  | x₁ | x₂ | c | d => simp only [coordinate, toQuotient_X, freeVariable]
  | y₁ =>
    have h : quotientMap R (equation R .leftY) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (equation_mem_graphIdeal R .leftY)
    simp only [equation, map_sub, map_add, map_mul, sub_eq_zero] at h
    simpa only [coordinate, map_add, map_mul, toQuotient_X, freeVariable] using h.symm
  | y₂ =>
    have h : quotientMap R (equation R .rightY) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (equation_mem_graphIdeal R .rightY)
    simp only [equation, map_sub, map_add, map_mul, sub_eq_zero] at h
    simpa only [coordinate, map_add, map_mul, toQuotient_X, freeVariable] using h.symm
  | a =>
    have h : quotientMap R (equation R .xSum) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (equation_mem_graphIdeal R .xSum)
    simp only [equation, map_sub, map_add, sub_eq_zero] at h
    simpa only [coordinate, map_add, toQuotient_X, freeVariable] using h.symm
  | b =>
    have h : quotientMap R (equation R .xProduct) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (equation_mem_graphIdeal R .xProduct)
    simp only [equation, map_add, map_mul, add_eq_zero_iff_eq_neg] at h
    simpa only [coordinate, map_neg, map_mul, toQuotient_X, freeVariable] using h.symm

/-- The coordinate ring of the equations is the polynomial ring in four variables. -/
def quotientEquiv : (Ambient R ⧸ graphIdeal R) ≃ₐ[R] Coordinates R :=
  AlgEquiv.ofAlgHom (fromQuotient R) (toQuotient R)
    (fromQuotient_comp_toQuotient R) (toQuotient_comp_fromQuotient R)

@[simp] theorem quotientEquiv_mk (f : Ambient R) :
    quotientEquiv R (Ideal.Quotient.mk (graphIdeal R) f) = chartMap R f := rfl

/-- An ambient coordinate difference cutting out the complement of the distinct-`x` locus. -/
def separation : Coordinates R := X .x₁ - X .x₂

/-- The polynomial parametrization restricted to the distinct-`x` principal open. -/
def openChartMap :
    Ambient R →ₐ[R] Localization.Away (separation R) :=
  (IsScalarTower.toAlgHom R (Coordinates R) (Localization.Away (separation R))).comp (chartMap R)

@[simp] theorem openChartMap_X (i : AmbientVar) :
    openChartMap R (X i) = algebraMap (Coordinates R) (Localization.Away (separation R))
      (coordinate R i) := by
  rw [openChartMap, AlgHom.comp_apply, chartMap_X]
  rfl

/-- The linear parts of the chart equations at the all-zero point. -/
def tangentEquations : (AmbientVar → R) →ₗ[R] (Equation → R) where
  toFun v
    | .xSum => v .a - (v .x₁ + v .x₂)
    | .xProduct => v .b
    | .leftY => v .y₁ - v .d
    | .rightY => v .y₂ - v .d
  map_add' v w := by ext i; cases i <;> simp <;> abel
  map_smul' s v := by ext i; cases i <;> simp [mul_sub, mul_add]

/-- Velocity in the graph chart, parameterized by the four free coordinates. -/
def tangentMap : (ChartVar → R) →ₗ[R] (AmbientVar → R) where
  toFun v
    | .x₁ => v .x₁
    | .x₂ => v .x₂
    | .y₁ | .y₂ => v .d
    | .a => v .x₁ + v .x₂
    | .b => 0
    | .c => v .c
    | .d => v .d
  map_add' v w := by
    ext i
    cases i <;> simp
    abel
  map_smul' s v := by ext i; cases i <;> simp [mul_add]

theorem tangentMap_injective : Function.Injective (tangentMap R) := by
  intro v w h
  funext i
  have h' := congrFun h (freeVariable i)
  cases i <;> exact h'

theorem tangentMap_range : LinearMap.range (tangentMap R) =
    LinearMap.ker (tangentEquations R) := by
  ext v
  rw [LinearMap.mem_range, LinearMap.mem_ker, funext_iff]
  constructor
  · rintro ⟨w, rfl⟩ i
    cases i <;> simp [tangentMap, tangentEquations]
  · intro hv
    refine ⟨v ∘ freeVariable, ?_⟩
    funext i
    cases i with
    | x₁ | x₂ | c | d => rfl
    | y₁ => simpa [tangentMap, tangentEquations, freeVariable, sub_eq_zero] using
        (sub_eq_zero.mp (hv .leftY) : v .y₁ = v .d).symm
    | y₂ => simpa [tangentMap, tangentEquations, freeVariable, sub_eq_zero] using
        (sub_eq_zero.mp (hv .rightY) : v .y₂ = v .d).symm
    | a => simpa [tangentMap, tangentEquations, freeVariable, sub_eq_zero] using
        (sub_eq_zero.mp (hv .xSum) : v .a = v .x₁ + v .x₂).symm
    | b => exact (hv .xProduct).symm

/-- The tangent space of the affine equation chart at zero is free on four velocities. -/
def tangentEquiv : (ChartVar → R) ≃ₗ[R] LinearMap.ker (tangentEquations R) :=
  (LinearEquiv.ofInjective (tangentMap R) (tangentMap_injective R)).trans
    (LinearEquiv.ofEq _ _ (tangentMap_range R))

/-- The weight of an ambient coordinate under pullback by `x ↦ u*x, y ↦ v*y`. -/
def coordinateWeight (u v : Rˣ) : AmbientVar → R
  | .x₁ | .x₂ | .a => ↑u
  | .y₁ | .y₂ | .d => ↑v
  | .b => (↑u : R) ^ 2
  | .c => ↑(u⁻¹ * v)

/-- Pullback of the ambient coordinates by a rescaling of the plane. -/
def rescale (u v : Rˣ) : Ambient R →ₐ[R] Ambient R :=
  aeval fun i => C (coordinateWeight R u v i) * X i

end QtSelection.Geometry.TwoPointChart
