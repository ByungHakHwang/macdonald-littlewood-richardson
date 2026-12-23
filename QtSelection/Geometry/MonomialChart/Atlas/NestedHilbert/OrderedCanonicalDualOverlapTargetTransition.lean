import QtSelection.Geometry.AffineFamily.FamilyDeterminantCongrPolynomial
import QtSelection.Geometry.AffineFamily.FamilyDeterminantDualCoefficientEvaluation
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualOverlapTargetCoefficientCoordinates
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedLargerDeterminantOverlapSecond
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedLargerDeterminantOverlapComparison

/-!
# Native transition on the two larger determinant coordinates
-/

noncomputable section

-- The unused section variable check searches each proof term without a
-- cache. It is a large part of the elaboration time of this module.
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Module Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily Canonical Character Representable QuadraticChart

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 2000000

private theorem affineDeterminantTensorFunctional_tmul
    {S A : Type u} [CommRing S] [CommRing A] [Algebra S A]
    (W : ModuleCat.{u} S) (v : W →ₗ[S] S) (a : A) (x : W) :
    affineDeterminantTensorFunctional S A W v (a ⊗ₜ[S] x) = a * algebraMap S A (v x) := by
  change LinearMap.liftBaseChange A ((Algebra.linearMap S A).comp v) (a ⊗ₜ[S] x) = _
  simp only [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, Algebra.linearMap_apply, smul_eq_mul]

private theorem affineDeterminantTensorFunctional_mappedTmul
    {S A B : Type u} [CommRing S] [CommRing A] [CommRing B] [Algebra S A] [Algebra S B]
    (W W' : ModuleCat.{u} S) (e : A ≃ₐ[S] B)
    (v : W →ₗ[S] S) (v' : W' →ₗ[S] S) (a : A) (x : W) (y : W')
    (h : v' y = v x) :
    affineDeterminantTensorFunctional S B W' v' (e a ⊗ₜ[S] y) =
      e (affineDeterminantTensorFunctional S A W v (a ⊗ₜ[S] x)) := by
  have h₁ := affineDeterminantTensorFunctional_tmul W' v' (e a) y
  have h₂ := affineDeterminantTensorFunctional_tmul W v a x
  have hm : e a * algebraMap S B (v' y) = e (a * algebraMap S A (v x)) := by
    rw [h, map_mul, AlgEquiv.commutes]
  exact h₁.trans (hm.trans (congrArg e h₂).symm)

set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "R₁" => nestedChartRing K D E
local notation "R₂" => nestedChartRing K D' E'
local notation "A₁" => nestedOrderedChartTensorRing K D E
local notation "A₂" => nestedOrderedChartTensorRing K D' E'
local notation "T" => nestedChartOverlapRing K D E D' E'
local notation "B₁" => orderedChartFiberRing K D T
local notation "B₂" => orderedChartFiberRing K D' T
local notation "j₁" => nestedChartToGlobal K D E hn hm
local notation "j₂" => nestedChartToGlobal K D' E' hn hm
local notation "V" => (j₁).opensRange ⊓ (j₂).opensRange
local notation "G" => orderedNestedLargerDeterminantDirectImage K k
local notation "f₁" => nestedChartOverlapFirstCoeffHom K D E D' E'
local notation "f₂" => nestedChartOverlapSecondCoeffHom K D E D' E' hn hm
local notation "q₁" => Spec.map (CommRingCat.ofHom (f₁).toRingHom) ≫ (j₁)
local notation "q₂" => Spec.map (CommRingCat.ofHom (f₂).toRingHom) ≫ (j₂)
local notation "ι" => nestedHilbertInclusion K (k + 1) ((k + 1) + 1)
local notation "Family[" q "]" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) ((q) ≫ (ι))
local notation "Q₁" => Family[orderedNestedTensorChartBasePoint K k D E]
local notation "Q₂" => Family[orderedNestedTensorChartBasePoint K k D' E']
local notation "QT₁" => Family[q₁]
local notation "QT₂" => Family[q₂]
local notation "Wedge[" C "," Q "]" => ⋀[C]^((k + 1) + 1) (Plane («R» := C) ⧸ (Q).ideal)
local notation "DMod[" C "," Q "]" => ModuleCat.of C (Dual C (Wedge[C,Q]))
local notation "v" => largerFerrersDeterminantFramePolynomials K k E
local notation "Eval[" C "," Q "]" => Module.Dual.eval C (Wedge[C,Q])
  (exteriorPower.ιMulti C ((k + 1) + 1) (fun i ↦ Ideal.Quotient.mk (Q).ideal
    (MvPolynomial.map (algebraMap K C) ((v) i))))
local notation "β" => orderedChartFiberOverlapEquiv K D D' hn T
  (orderedNestedOverlapSmaller_classifying_eq K k D D' E E')
local notation "α₁" => orderedChartFiberCoefficientHom K D R₁ T
  (orderedNestedOverlapFirstCoeffOverSmaller K k D E D' E')
local notation "α₂" => orderedChartFiberCoefficientHom K D' R₂ T
  (orderedNestedOverlapSecondCoeffOverSmaller K k D E D' E')
local notation "H₁" => DMod[T,QT₁]
local notation "H₂" => DMod[T,QT₂]
local notation "d₁" => familyDeterminantDualCoefficientEquiv (Q₁) (QT₁)
  (nestedChartRefinement_largeFamily K D E hn (f₁))
local notation "d₂" => familyDeterminantDualCoefficientEquiv (Q₂) (QT₂)
  (nestedChartRefinement_largeFamily K D' E' hn (f₂))
local notation "e₁" => orderedCanonicalDualOverlapTargetSectionIso K k D E D' E'
local notation "c" => orderedCanonicalDualOverlapTargetRestrictedSectionIso K k D E D' E'
local notation "secondDual[" l "]" => (familyDeterminantCoefficientMapOfEq_isBaseChange (Q₂) (QT₂)
  (nestedChartRefinement_largeFamily K D' E' hn (f₂))).toDual l
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))

attribute [local instance] nestedChartOverlapAlgebra orderedLargerDeterminantOverlapSecondBaseAlgebra
  orderedNestedOverlapFirstSmallerAlgebra orderedNestedOverlapSecondSmallerAlgebra

omit [Algebra ℚ K] [IsAlgClosed K] in
/-- The two affine descriptions classify literally the same larger family. -/
theorem orderedLargerDeterminantOverlapFamily_eq : (QT₁) = (QT₂) :=
  congrArg (fun q : Spec (CommRingCat.of T) ⟶ nestedHilbertScheme K (k + 1) ((k + 1) + 1) ↦ Family[q])
    (@id ((q₁) = (q₂)) (nestedChartOverlapClassifying_eq K (n := k + 1) hn D D' E E'))

variable [Flat (isospectralToHilbert K (Nat.succ_pos k))]

local notation "η" => familyDeterminantDualCongr (QT₂) (QT₁)
  (orderedLargerDeterminantOverlapFamily_eq K k D E D' E').symm

private theorem orderedCanonicalDualOverlapFirstTargetGenerator_eval
    (z : A₁ ⊗[R₁] DMod[R₁,Q₁]) :
    affineDeterminantTensorFunctional T B₁ H₁ (Eval[T,QT₁])
      ((c).hom (orderedNestedOverlapDeterminantGenerator_first K k D E D' E' z)) =
    (α₁) (affineDeterminantTensorFunctional R₁ A₁ (DMod[R₁,Q₁]) (Eval[R₁,Q₁]) z) := by
  have hScalar : (algebraMap R₁ T).comp (algebraMap K R₁) = algebraMap K T :=
    RingHom.ext (f₁).commutes
  have hl (l : DMod[R₁,Q₁]) :
      (Eval[T,QT₁]) ((d₁) ((1 : T) ⊗ₜ[R₁] l)) = algebraMap R₁ T ((Eval[R₁,Q₁]) l) :=
    familyDeterminantDualCoefficientEquiv_eval_polynomial (Q₁) (QT₁)
      (nestedChartRefinement_largeFamily K D E hn (f₁)) hScalar l (v)
  have h := orderedCanonicalDualOverlapTargetRestrictedSectionIso_hom_native K k D E D' E'
    (orderedNestedOverlapDeterminantGenerator_first K k D E D' E' z)
  have hx := orderedNestedOverlapFirstDeterminantSectionIso_hom_generator_functional
    K k D E D' E' (H₁) (d₁) (Eval[R₁,Q₁]) (Eval[T,QT₁]) hl z
  with_reducible_and_instances exact (congrArg (affineDeterminantTensorFunctional T B₁ H₁ (Eval[T,QT₁])) h).trans hx

private theorem orderedCanonicalDualOverlapSecondTargetTensor_eval
    (a : A₂) (l : DMod[R₂,Q₂]) :
    affineDeterminantTensorFunctional T B₂ H₂ (Eval[T,QT₂])
      ((α₂) a ⊗ₜ[T] (d₂) ((1 : T) ⊗ₜ[R₂] l)) =
    (α₂) (affineDeterminantTensorFunctional R₂ A₂ (DMod[R₂,Q₂]) (Eval[R₂,Q₂]) (a ⊗ₜ[R₂] l)) := by
  have hScalar : (algebraMap R₂ T).comp (algebraMap K R₂) = algebraMap K T :=
    RingHom.ext (f₂).commutes
  have hl (w : DMod[R₂,Q₂]) :
      (Eval[T,QT₂]) ((d₂) ((1 : T) ⊗ₜ[R₂] w)) = algebraMap R₂ T ((Eval[R₂,Q₂]) w) :=
    familyDeterminantDualCoefficientEquiv_eval_polynomial (Q₂) (QT₂)
      (nestedChartRefinement_largeFamily K D' E' hn (f₂)) hScalar w (v)
  let P := affineDeterminantTensorFunctional T B₂ H₂ (Eval[T,QT₂])
  have h := orderedNestedOverlapSecondDeterminantSectionIso_hom_generator_tmul
    K k D E D' E' (H₂) (d₂) a l
  exact (congrArg P h.symm).trans
    (orderedNestedOverlapSecondDeterminantSectionIso_hom_generator_functional
      K k D E D' E' (H₂) (d₂) (Eval[R₂,Q₂]) (Eval[T,QT₂]) hl _)

private theorem orderedCanonicalDualOverlapTransportedTargetTensor_eval
    (a : A₂) (l : DMod[R₂,Q₂]) :
    affineDeterminantTensorFunctional T B₁ H₁ (Eval[T,QT₁])
      ((β) ((α₂) a) ⊗ₜ[T] (η) (secondDual[l])) =
    (β) ((α₂) (affineDeterminantTensorFunctional R₂ A₂ (DMod[R₂,Q₂]) (Eval[R₂,Q₂]) (a ⊗ₜ[R₂] l))) := by
  let l₁ := Eval[T,QT₁]
  let l₂ := Eval[T,QT₂]
  let b := (α₂) a
  let w := (d₂) ((1 : T) ⊗ₜ[R₂] l)
  have hD : w = secondDual[l] :=
    familyDeterminantDualCoefficientEquiv_one_tmul (Q₂) (QT₂)
      (nestedChartRefinement_largeFamily K D' E' hn (f₂)) l
  have hSame : l₁ ((η) (secondDual[l])) = l₂ (secondDual[l]) :=
    familyDeterminantDualCongr_ιMulti_polynomial (QT₂) (QT₁)
      (orderedLargerDeterminantOverlapFamily_eq K k D E D' E').symm (secondDual[l])
      (fun i ↦ MvPolynomial.map (algebraMap K T) ((v) i))
  have hEval : l₁ ((η) (secondDual[l])) = l₂ w := hSame.trans (congrArg l₂ hD.symm)
  have hMul := affineDeterminantTensorFunctional_mappedTmul (S := T) (A := B₂) (B := B₁)
    (H₂) (H₁) (β) l₂ l₁ b w ((η) (secondDual[l])) hEval
  exact hMul.trans (congrArg (β) (orderedCanonicalDualOverlapSecondTargetTensor_eval K k D E D' E' a l))

private theorem orderedCanonicalDualOverlapTargetSectionIso_eq_of_polynomialEvaluation
    (x : Γ(G, V)) (y : B₁ ⊗[T] (H₁))
    (h : affineDeterminantTensorFunctional T B₁ H₁ (Eval[T,QT₁]) y =
      orderedLargerDeterminantOverlapPolynomialEvaluation K k D E D' E' x) :
    @Eq (B₁ ⊗[T] (H₁)) ((e₁).hom x) y := by
  set_option backward.isDefEq.respectTransparency true in
    have hc := orderedLargerDeterminantOverlapFirstCoordinate_eq_of_polynomialEvaluation K k D E D' E'
        (H₁) (c) (Eval[T,QT₁]) (orderedCanonicalDualOverlapFirstTargetGenerator_eval K k D E D' E') x y h
  have hCoord : @Eq (B₁ ⊗[T] (H₁)) ((c).hom x) y := hc
  exact (orderedCanonicalDualOverlapTargetRestrictedSectionIso_hom_apply K k D E D' E' x).symm.trans hCoord

/-- Under the first native coordinate, a generator from the second
chart applies both the ordered algebra and determinant-dual transitions. -/
theorem orderedCanonicalDualOverlapTargetSectionIso_hom_second_tmul
    (a : A₂) (l : DMod[R₂,Q₂]) :
    @Eq (B₁ ⊗[T] (H₁))
      ((e₁).hom (orderedNestedOverlapDeterminantGenerator_second K k D E D' E' (a ⊗ₜ[R₂] l)))
      ((β) ((α₂) a) ⊗ₜ[T] (η) (secondDual[l])) := by
  have hVal := orderedCanonicalDualOverlapTransportedTargetTensor_eval K k D E D' E' a l
  exact orderedCanonicalDualOverlapTargetSectionIso_eq_of_polynomialEvaluation K k D E D' E' _ _
    (hVal.trans (orderedLargerDeterminantOverlapPolynomialEvaluation_second K k D E D' E'
      (a ⊗ₜ[R₂] l)).symm)

end QtSelection.Geometry.MonomialChart.Atlas
