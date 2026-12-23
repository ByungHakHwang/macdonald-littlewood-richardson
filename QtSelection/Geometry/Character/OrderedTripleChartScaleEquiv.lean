import QtSelection.Geometry.Character.OrderedPolynomialScaleInverse
import QtSelection.Geometry.Character.OrderedTripleChartScale
import QtSelection.Geometry.Character.TripleChartTorus

/-!
# Inverting the torus on the actual ordered triple chart algebra
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Character Representable


variable (K : Type u) [Field K]
variable (R : Type u) [CommRing R] [Algebra K R]
variable (a b : Kˣ) (σ : R ≃ₐ[K] R)

section Factor

variable {r : ℕ} (F : FerrersIndex.{u} r)
variable [Algebra (CoordinateRing K (ferrersWords F)) R]

local notation "S" => CoordinateRing K (ferrersWords F)
local notation "A" => orderedChartFiberRing K F R

/-- The inverse base map is compatible with the inverse scaling of each
Ferrers coordinate ring. -/
theorem chartScaleCompatibility_inverse
    (hc : σ.toRingHom.comp (algebraMap S R) =
      (algebraMap S R).comp (chartScale K (ferrersWords F) a b).toRingHom) :
    σ.symm.toRingHom.comp (algebraMap S R) =
      (algebraMap S R).comp (chartScale K (ferrersWords F) a⁻¹ b⁻¹).toRingHom := by
  apply RingHom.ext
  intro x
  apply σ.injective
  change σ (σ.symm (algebraMap S R x)) =
    (σ.toRingHom.comp (algebraMap S R)) (chartScale K (ferrersWords F) a⁻¹ b⁻¹ x)
  rw [AlgEquiv.apply_symm_apply, hc]
  exact congrArg (algebraMap S R) ((chartScaleEquiv (w := ferrersWords F) a b).apply_symm_apply x).symm

variable [IsScalarTower K (CoordinateRing K (ferrersWords F)) R]

private theorem fiberScaleOver_eval
    (hc : σ.toRingHom.comp (algebraMap S R) =
      (algebraMap S R).comp (chartScale K (ferrersWords F) a b).toRingHom) :
    (orderedChartFiberScaleOver K F R a b σ.toRingHom hc).comp
        (orderedChartFiberEval K F R).toRingHom =
      (orderedChartFiberEval K F R).toRingHom.comp
        (orderedPolynomialScaleOver r (algebraMap K R (a : K)) (algebraMap K R (b : K)) σ.toRingHom) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change orderedChartFiberScaleOver K F R a b σ.toRingHom hc (orderedChartFiberEval K F R (C r)) =
      orderedChartFiberEval K F R (orderedPolynomialScaleOver _ _ _ _ (C r))
    rw [orderedPolynomialScaleOver_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
      orderedChartFiberScaleOver_algebraMap]
  · intro i
    change orderedChartFiberScaleOver K F R a b σ.toRingHom hc (orderedChartFiberEval K F R (X i)) =
      orderedChartFiberEval K F R (orderedPolynomialScaleOver _ _ _ _ (X i))
    rw [orderedPolynomialScaleOver_X, map_smul]
    simpa only [orderedChartFiberEval, aeval_X] using
      orderedChartFiberScaleOver_coordinate K F R a b σ.toRingHom hc i

private theorem fiberScaleOver_inverse_apply
    (hc : σ.toRingHom.comp (algebraMap S R) =
      (algebraMap S R).comp (chartScale K (ferrersWords F) a b).toRingHom)
    (hc' : σ.symm.toRingHom.comp (algebraMap S R) =
      (algebraMap S R).comp (chartScale K (ferrersWords F) a⁻¹ b⁻¹).toRingHom)
    (z : A) :
    orderedChartFiberScaleOver K F R a⁻¹ b⁻¹ σ.symm.toRingHom hc'
      (orderedChartFiberScaleOver K F R a b σ.toRingHom hc z) = z := by
  obtain ⟨p, rfl⟩ := orderedChartFiberEval_surjective K F R z
  let f := orderedPolynomialScaleOver r (algebraMap K R (a : K)) (algebraMap K R (b : K)) σ.toRingHom
  let g := orderedPolynomialScaleOver r (algebraMap K R (↑a⁻¹ : K)) (algebraMap K R (↑b⁻¹ : K)) σ.symm.toRingHom
  have hf := DFunLike.congr_fun (fiberScaleOver_eval K R a b σ F hc) p
  have hg := DFunLike.congr_fun (fiberScaleOver_eval K R a⁻¹ b⁻¹ σ.symm F hc') (f p)
  change orderedChartFiberScaleOver K F R a b σ.toRingHom hc
    (orderedChartFiberEval K F R p) = orderedChartFiberEval K F R (f p) at hf
  change orderedChartFiberScaleOver K F R a⁻¹ b⁻¹ σ.symm.toRingHom hc'
    (orderedChartFiberEval K F R (f p)) = orderedChartFiberEval K F R (g (f p)) at hg
  rw [hf, hg]
  exact congrArg (orderedChartFiberEval K F R)
    (DFunLike.congr_fun (orderedPolynomialScaleOver_comp_inverse K R a b σ r) p)

end Factor

variable {n m : ℕ} (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m)
variable (L : FerrersIndex.{u} (n + m))
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]

local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "C" => orderedChartFiberRing K L R
local notation "U" => A ⊗[R] B
local notation "T" => U ⊗[R] C

local instance orderedTripleEquivInputRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance orderedTripleEquivInputAlgebra : Algebra R U :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)
local instance orderedTripleEquivRing : CommRing T :=
  @Algebra.TensorProduct.instCommRing R U C inferInstance inferInstance inferInstance
    inferInstance inferInstance

variable
  (h₁ : σ.toRingHom.comp (algebraMap (CoordinateRing K (ferrersWords D)) R) =
    (algebraMap (CoordinateRing K (ferrersWords D)) R).comp (chartScale K (ferrersWords D) a b).toRingHom)
  (h₂ : σ.toRingHom.comp (algebraMap (CoordinateRing K (ferrersWords E)) R) =
    (algebraMap (CoordinateRing K (ferrersWords E)) R).comp (chartScale K (ferrersWords E) a b).toRingHom)
  (h₃ : σ.toRingHom.comp (algebraMap (CoordinateRing K (ferrersWords L)) R) =
    (algebraMap (CoordinateRing K (ferrersWords L)) R).comp (chartScale K (ferrersWords L) a b).toRingHom)

variable
  (h₁' : σ.symm.toRingHom.comp (algebraMap (CoordinateRing K (ferrersWords D)) R) =
    (algebraMap (CoordinateRing K (ferrersWords D)) R).comp (chartScale K (ferrersWords D) a⁻¹ b⁻¹).toRingHom)
  (h₂' : σ.symm.toRingHom.comp (algebraMap (CoordinateRing K (ferrersWords E)) R) =
    (algebraMap (CoordinateRing K (ferrersWords E)) R).comp (chartScale K (ferrersWords E) a⁻¹ b⁻¹).toRingHom)
  (h₃' : σ.symm.toRingHom.comp (algebraMap (CoordinateRing K (ferrersWords L)) R) =
    (algebraMap (CoordinateRing K (ferrersWords L)) R).comp (chartScale K (ferrersWords L) a⁻¹ b⁻¹).toRingHom)

local notation "s" => orderedTripleChartScaleOver K D E L R a b σ.toRingHom h₁ h₂ h₃
local notation "sInv" => orderedTripleChartScaleOver K D E L R a⁻¹ b⁻¹ σ.symm.toRingHom h₁' h₂' h₃'

private theorem orderedTripleChartScaleOver_inverse_apply (z : T) : sInv (s z) = z := by
  have hInput (z : U) :
      orderedChartInputScaleOver K D E R a⁻¹ b⁻¹ σ.symm.toRingHom h₁' h₂'
        (orderedChartInputScaleOver K D E R a b σ.toRingHom h₁ h₂ z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [orderedChartInputScaleOver_tmul, fiberScaleOver_inverse_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [orderedTripleChartScaleOver_tmul, hInput, fiberScaleOver_inverse_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

omit h₁' h₂' h₃' in
/-- The simultaneous ordered torus over a coefficient automorphism is a
ring automorphism, with all three label factors scaled together. -/
def orderedTripleChartScaleEquiv : T ≃+* T := by
  let h₁' := chartScaleCompatibility_inverse K R a b σ D h₁
  let h₂' := chartScaleCompatibility_inverse K R a b σ E h₂
  let h₃' := chartScaleCompatibility_inverse K R a b σ L h₃
  let inverse := orderedTripleChartScaleOver K D E L R a⁻¹ b⁻¹ σ.symm.toRingHom h₁' h₂' h₃'
  refine { s with
    invFun := inverse
    left_inv := orderedTripleChartScaleOver_inverse_apply K R a b σ D E L h₁ h₂ h₃ h₁' h₂' h₃'
    right_inv := ?_ }
  intro z
  change s (inverse z) = z
  have hh := orderedTripleChartScaleOver_inverse_apply K R a⁻¹ b⁻¹ σ.symm D E L h₁' h₂' h₃'
  simpa only [inv_inv, AlgEquiv.symm_symm] using hh h₁ h₂ h₃ z

end QtSelection.Geometry.MonomialChart.Atlas
