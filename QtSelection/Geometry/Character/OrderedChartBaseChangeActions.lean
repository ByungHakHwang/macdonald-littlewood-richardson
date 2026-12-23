import QtSelection.Algebra.TensorProductSemiconj
import QtSelection.Geometry.Character.OrderedTripleChartBaseChange
import QtSelection.Geometry.Character.OrderedTripleChartScale
import QtSelection.Geometry.Punctual.OrderedTripleChartRelabel

/-!
# Coefficient maps on specialized ordered chart fibres
-/

noncomputable section

open scoped TensorProduct

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Punctual

section Factor

variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n)
set_option quotPrecheck false
set_option hygiene false
local notation "A" => orderedChartFiberRing K D R
local notation "A'" => orderedChartFiberRing K D S
local notation "C" => CoordinateRing K (ferrersWords D)
local notation "B" => reducedOrderedChartRing K D
local notation "extend" => orderedChartFiberCoefficientBaseChange K D R S
set_option hygiene true

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords D)) S]
  [IsScalarTower (CoordinateRing K (ferrersWords D)) R S]

/-- Each factor's actual label action commutes with extension of coefficients. -/
theorem orderedChartFiberCoefficientBaseChange_relabel (σ : Equiv.Perm (OrderedLabel.{u} n))
    (s : S) (x : A) :
    extend (s ⊗ₜ[R] orderedChartFiberRelabel K D R σ x) =
      orderedChartFiberRelabel K D S σ (extend (s ⊗ₜ[R] x)) := by
  refine Algebra.tmul_semiconj_of_tmul_tmul extend (orderedChartFiberRelabel K D R σ) (orderedChartFiberRelabel K D S σ) s (fun r z ↦ ?_) x
  change extend (s ⊗ₜ[R] Algebra.TensorProduct.map (AlgHom.id R R)
      (reducedOrderedChartRelabel K D σ) (r ⊗ₜ[C] z)) =
    Algebra.TensorProduct.map (AlgHom.id S S) (reducedOrderedChartRelabel K D σ)
      (extend (s ⊗ₜ[R] (r ⊗ₜ[C] z)))
  simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, orderedChartFiberCoefficientBaseChange_tmul]

omit [Algebra R S] [Algebra C R] [IsScalarTower C R S] in
private theorem orderedChartFiberScale_tmul (a b : Kˣ) (h : ChartScaleFixed K D S a b) (s : S) (z : B) :
    orderedChartFiberScale K D S a b h (s ⊗ₜ[C] z) =
      s ⊗ₜ[C] reducedOrderedChartScale K D a b z := by
  unfold orderedChartFiberScale
  rw [AlgHom.liftEquiv_tmul]
  change s • ((1 : S) ⊗ₜ[C] reducedOrderedChartScale K D a b z) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- At a fixed coefficient point the moving-base torus action on each
actual ordered chart factor specializes to its native fibre action. -/
theorem orderedChartFiberCoefficientBaseChange_scale (a b : Kˣ) (σ : R →+* R)
    (hR : σ.comp (algebraMap C R) = (algebraMap C R).comp (chartScale K (ferrersWords D) a b).toRingHom)
    (hS : ChartScaleFixed K D S a b) (hPoint : ∀ r, algebraMap R S (σ r) = algebraMap R S r)
    (s : S) (x : A) :
    extend (s ⊗ₜ[R] orderedChartFiberScaleOver K D R a b σ hR x) =
      orderedChartFiberScale K D S a b hS (extend (s ⊗ₜ[R] x)) := by
  refine Algebra.tmul_semiconj_of_tmul_tmul extend (orderedChartFiberScaleOver K D R a b σ hR)
    (orderedChartFiberScale K D S a b hS) s (fun r z ↦ ?_) x
  rw [orderedChartFiberScaleOver_tmul, orderedChartFiberCoefficientBaseChange_tmul,
      orderedChartFiberCoefficientBaseChange_tmul, orderedChartFiberScale_tmul, Algebra.smul_def,
      Algebra.smul_def, hPoint]

end Factor

section Triple

variable (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords E)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [Algebra (CoordinateRing K (ferrersWords D)) S]
  [Algebra (CoordinateRing K (ferrersWords E)) S]
  [Algebra (CoordinateRing K (ferrersWords L)) S]
  [IsScalarTower (CoordinateRing K (ferrersWords D)) R S]
  [IsScalarTower (CoordinateRing K (ferrersWords E)) R S]
  [IsScalarTower (CoordinateRing K (ferrersWords L)) R S]

local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "C" => orderedChartFiberRing K L R
local notation "U" => A ⊗[R] B
local notation "T" => U ⊗[R] C
local notation "A'" => orderedChartFiberRing K D S
local notation "B'" => orderedChartFiberRing K E S
local notation "C'" => orderedChartFiberRing K L S
local notation "U'" => A' ⊗[S] B'
local notation "T'" => U' ⊗[S] C'

local instance orderedTripleBaseChangeActionsInputRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance inferInstance inferInstance
local instance orderedTripleBaseChangeActionsInputAlgebra : Algebra R U :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)
local instance orderedTripleBaseChangeActionsTripleRing : CommRing T :=
  @Algebra.TensorProduct.instCommRing R U C inferInstance inferInstance inferInstance inferInstance inferInstance
local instance orderedTripleBaseChangeActionsTripleAlgebra : Algebra R T :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := U) («B» := C)
local instance orderedTripleBaseChangeActionsExtendedInputRing : CommRing U' :=
  @Algebra.TensorProduct.instCommRing S A' B' inferInstance inferInstance inferInstance inferInstance inferInstance
local instance orderedTripleBaseChangeActionsExtendedInputAlgebra : Algebra S U' :=
  Algebra.TensorProduct.leftAlgebra (R := S) (S := S) («A» := A') («B» := B')
local instance orderedTripleBaseChangeActionsExtendedTripleRing : CommRing T' :=
  @Algebra.TensorProduct.instCommRing S U' C' inferInstance inferInstance inferInstance inferInstance inferInstance
local instance orderedTripleBaseChangeActionsExtendedTripleAlgebra : Algebra S T' :=
  Algebra.TensorProduct.leftAlgebra (R := S) (S := S) («A» := U') («B» := C')

local notation "extend" => orderedTripleChartCoefficientBaseChange K D E L R S

variable (a b : Kˣ) (σ : R →+* R)
variable
  (h₁ : σ.comp (algebraMap (CoordinateRing K (ferrersWords D)) R) =
    (algebraMap (CoordinateRing K (ferrersWords D)) R).comp (chartScale K (ferrersWords D) a b).toRingHom)
  (h₂ : σ.comp (algebraMap (CoordinateRing K (ferrersWords E)) R) =
    (algebraMap (CoordinateRing K (ferrersWords E)) R).comp (chartScale K (ferrersWords E) a b).toRingHom)
  (h₃ : σ.comp (algebraMap (CoordinateRing K (ferrersWords L)) R) =
    (algebraMap (CoordinateRing K (ferrersWords L)) R).comp (chartScale K (ferrersWords L) a b).toRingHom)
variable (h₁' : ChartScaleFixed K D S a b) (h₂' : ChartScaleFixed K E S a b) (h₃' : ChartScaleFixed K L S a b)

end Triple

end QtSelection.Geometry.MonomialChart.Atlas
