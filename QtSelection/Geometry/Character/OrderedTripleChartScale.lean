import QtSelection.Geometry.Character.OrderedMatchingScaleOverBase
import QtSelection.Geometry.Punctual.OrderedTripleHilbertChart

/-!
# Torus scaling of the actual ordered triple equations
-/

noncomputable section

open AlgebraicGeometry MvPolynomial
open scoped TensorProduct

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Character Representable

variable (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R]
set_option quotPrecheck false
set_option hygiene false
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "C" => orderedChartFiberRing K L R
local notation "U" => A ⊗[R] B
local notation "T" => U ⊗[R] C
local notation "f" => orderedChartInputScaleOver K D E R a b σ h₁ h₂
local notation "g" => orderedChartFiberScaleOver K L R a b σ h₃
local notation "weight[" j "]" => CycleForm.pencilWeights
  (algebraMap K R (a : K)) (algebraMap K R (b : K)) (Prod.snd j)
local notation "input" => orderedChartInputEval K D E R
local notation "output" => orderedChartFiberEval K L R
local notation "c" => isospectralTripleHilbertChart K D E L R hn hm h
local notation "e" => orderedUnionTripleChartEquation K hn hm h (c)
set_option hygiene true

variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable (a b : Kˣ) (σ : R →+* R)
variable
  (h₁ : σ.comp (algebraMap (CoordinateRing K (ferrersWords D)) R) =
    (algebraMap (CoordinateRing K (ferrersWords D)) R).comp (chartScale K (ferrersWords D) a b).toRingHom)
  (h₂ : σ.comp (algebraMap (CoordinateRing K (ferrersWords E)) R) =
    (algebraMap (CoordinateRing K (ferrersWords E)) R).comp (chartScale K (ferrersWords E) a b).toRingHom)
  (h₃ : σ.comp (algebraMap (CoordinateRing K (ferrersWords L)) R) =
    (algebraMap (CoordinateRing K (ferrersWords L)) R).comp (chartScale K (ferrersWords L) a b).toRingHom)

local instance orderedTripleScaleInputRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance orderedTripleScaleInputAlgebra : Algebra R U :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)
local instance orderedTripleScaleRing : CommRing T :=
  @Algebra.TensorProduct.instCommRing R U C inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance orderedTripleScaleAlgebra : Algebra R T :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := U) («B» := C)

/-- Scale all three actual ordered algebras over the moving coefficient ring. -/
def orderedTripleChartScaleOver : T →+* T :=
  Algebra.TensorProduct.mapRingHom σ (f) (g)
    (RingHom.ext (orderedChartInputScaleOver_algebraMap K D E R a b σ))
    (RingHom.ext (orderedChartFiberScaleOver_algebraMap K L R a b σ h₃))

local notation "s" => orderedTripleChartScaleOver K D E L R a b σ h₁ h₂ h₃

@[simp]
theorem orderedTripleChartScaleOver_tmul (u : U) (v : C) :
    s (u ⊗ₜ[R] v) = f u ⊗ₜ[R] g v :=
  Algebra.TensorProduct.mapRingHom_tmul ..

/-- The scaling applies the prescribed automorphism to the base coefficients. -/
theorem orderedTripleChartScaleOver_algebraMap (r : R) :
    s (algebraMap R T r) = algebraMap R T (σ r) := by
  change s (algebraMap R U r ⊗ₜ[R] (1 : C)) = algebraMap R U (σ r) ⊗ₜ[R] (1 : C)
  rw [orderedTripleChartScaleOver_tmul, map_one, orderedChartInputScaleOver_algebraMap]

variable [Algebra K R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]

private abbrev tripleOrderedCoordinate (_ : Type u) (d : ℕ) := OrderedLabel.{u} d × Bool
private abbrev tripleCoordinateEnumeration (_ : Type u) (d : ℕ) := orderedLabelCoordinateEquivFin.{u} d
local notation "ι" => tripleOrderedCoordinate K (n + m)
local notation "ξ" => tripleCoordinateEnumeration K (n + m)

include h₁ h₂ in
private theorem orderedTripleInputEval_scale (j : ι) :
    f (input (X j)) = (weight[j]) • input (X j) := by
  have hj := DFunLike.congr_fun (orderedChartInputScaleOver_comp_eval K D E R a b σ
    (h₁ := h₁) (h₂ := h₂)) (X j)
  simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    orderedPolynomialScaleOver_X, map_smul] using hj

include h₃ in
private theorem orderedTripleOutputEval_scale (j : ι) :
    g (output (X j)) = (weight[j]) • output (X j) := by
  simp only [orderedChartFiberEval, aeval_X, orderedChartFiberScaleOver_coordinate]

variable [CharZero K] (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

include h₁ h₂ h₃ in
/-- Each actual coordinate difference is multiplied by the weight of that
coordinate axis. -/
theorem orderedTripleChartScaleOver_equation (i : Fin (2 * (n + m))) :
    s (e i) = (weight[(ξ).symm i]) • e i := by
  rw [orderedUnionTripleHilbertChart_equation, map_sub, orderedTripleChartScaleOver_tmul,
    orderedTripleChartScaleOver_tmul, map_one, map_one, orderedTripleInputEval_scale,
    orderedTripleOutputEval_scale]
  simp only [smul_sub, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

end QtSelection.Geometry.MonomialChart.Atlas
