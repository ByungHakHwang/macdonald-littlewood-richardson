import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedLargerDeterminantDirectImageEvaluation

/-!
# The larger Ferrers polynomial frame on the ordered chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily Canonical Character QuadraticChart Representable QtSelection.Algebra

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable (K : Type u) [Field K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))

local notation "C" => CoordinateRing K (ferrersWords E)
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "p" => orderedNestedTensorChartBasePoint K k D E
local notation "F₀" => largerFerrersUniversalFamily K k E
local notation "F" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1)
  ((p) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
local notation "b" => Spec.algebraMap R A
local notation "N₀" => Plane («R» := C) ⧸ (F₀).ideal
local notation "N" => Plane («R» := R) ⧸ (F).ideal
local notation "V" => ⋀[R]^((k + 1) + 1) (N)

local instance largerDeterminantFerrersFrameAlgebra : Algebra C R :=
  (nestedChartLargerCoeffHom K k D E).toRingHom.toAlgebra

local notation "h" => (nestedChartSecondFamily_eq_baseChange K k D E).symm

/-- The polynomial tuple giving the standard ordered monomial basis of
the larger Ferrers family. -/
def largerFerrersDeterminantFramePolynomials : Fin ((k + 1) + 1) → Plane («R» := K) :=
  fun i ↦ word (ferrersWords E (ULift.up i))

local notation "v" => largerFerrersDeterminantFramePolynomials K k E

private def largerFerrersNestedQuotientBasis : Module.Basis (Fin ((k + 1) + 1)) R (N) :=
  let q := (familyQuotientCoefficientMap_isBaseChange R (F₀)).equiv.trans
    (Ideal.quotientEquivAlgOfEq R (congrArg AffineFamily.ideal (h))).toLinearEquiv
  let B : Module.Basis (Fin ((k + 1) + 1)) C (N₀) :=
    (homEquivChartIdeal (AlgHom.id K C)).basis.reindex Equiv.ulift
  (B.baseChange R).map q

private theorem largerFerrersNestedQuotientBasis_apply (i : Fin ((k + 1) + 1)) :
    largerFerrersNestedQuotientBasis K k D E i =
      Ideal.Quotient.mk (F).ideal (MvPolynomial.map (algebraMap K R) ((v) i)) := by
  let B : Module.Basis (Fin ((k + 1) + 1)) C (N₀) :=
    (homEquivChartIdeal (AlgHom.id K C)).basis.reindex Equiv.ulift
  let x : (N₀) := B i
  let e := (Ideal.quotientEquivAlgOfEq R (congrArg AffineFamily.ideal (h)))
  have hx : x = Ideal.Quotient.mk (F₀).ideal (word (ferrersWords E (ULift.up i))) := by
    change ((homEquivChartIdeal (AlgHom.id K C)).basis.reindex Equiv.ulift) i = _
    rw [Module.Basis.reindex_apply]
    exact ChartIdeal.basis_apply (homEquivChartIdeal (AlgHom.id K C)) (ULift.up i)
  unfold largerFerrersNestedQuotientBasis
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
  change e ((familyQuotientCoefficientMap_isBaseChange R (F₀)).equiv ((1 : R) ⊗ₜ[C] x)) = _
  rw [IsBaseChange.equiv_tmul, one_smul, hx, familyQuotientCoefficientMap_mk, Ideal.quotientEquivAlgOfEq_mk]
  apply congrArg (Ideal.Quotient.mk (F).ideal)
  simp [largerFerrersDeterminantFramePolynomials, word]

/-- Evaluation on the larger Ferrers polynomial wedge is invertible in
the native coordinates of the ordered tensor chart. -/
theorem orderedNestedLargerDeterminantChartPolynomialEvaluation_isIso :
    IsIso (orderedNestedLargerDeterminantChartPolynomialEvaluation K k D E (v)) := by
  let B := largerFerrersNestedQuotientBasis K k D E
  let w := exteriorPower.ιMulti R ((k + 1) + 1) (fun i ↦
    Ideal.Quotient.mk (F).ideal (MvPolynomial.map (algebraMap K R) ((v) i)))
  let f := topExteriorBasis B
  let d : Module.Dual R (V) ≃ₗ[R] R :=
    (f.constr R).symm.trans (LinearEquiv.funUnique Unit R R)
  have hB : w = f () := by
    change w = topExteriorBasis B ()
    rw [topExteriorBasis_apply]
    exact congrArg (exteriorPower.ιMulti R ((k + 1) + 1))
      (funext (fun i ↦ (largerFerrersNestedQuotientBasis_apply K k D E i).symm))
  have hd : Module.Dual.eval R (V) w = d.toLinearMap := by
    apply LinearMap.ext
    intro l
    change l w = (f.constr R).symm l ()
    rw [hB, Module.Basis.constr_symm_apply]
  unfold orderedNestedLargerDeterminantChartPolynomialEvaluation
  rw [hd]
  change IsIso ((Scheme.Modules.pullback (b)).map ((tilde.functor (CommRingCat.of R)).map d.toModuleIso.hom) ≫
    (schemeModulePullbackUnitIso (b)).hom)
  infer_instance

variable [Algebra ℚ K] [IsAlgClosed K] [Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- Evaluation on the larger Ferrers wedge remains invertible after
taking the ordered direct image and restricting to the chart. -/
theorem orderedNestedLargerDeterminantDirectImagePolynomialEvaluation_restrict_isIso :
    IsIso ((Scheme.Modules.restrictFunctor
      (nestedChartToGlobal K D E (Nat.succ_pos k) (Nat.succ_pos (k + 1)))).map
      (orderedNestedLargerDeterminantDirectImagePolynomialEvaluation K k (v))) := by
  let j := nestedChartToGlobal K D E (Nat.succ_pos k) (Nat.succ_pos (k + 1))
  let a := (Scheme.Modules.restrictFunctor j).map
    (orderedNestedLargerDeterminantDirectImagePolynomialEvaluation K k (v))
  let t := (orderedNestedTensorChartPushforwardUnitIso K k D E).hom
  let _ : IsIso (orderedNestedLargerDeterminantChartPolynomialEvaluation K k D E (v)) :=
    orderedNestedLargerDeterminantChartPolynomialEvaluation_isIso K k D E
  have hIso : IsIso (a ≫ t) := by
    change IsIso ((Scheme.Modules.restrictFunctor j).map
      (orderedNestedLargerDeterminantDirectImagePolynomialEvaluation K k (v)) ≫ t)
    rw [orderedCanonicalDualTargetChartCoordinates_hom_polynomialEvaluation]
    infer_instance
  exact IsIso.of_isIso_comp_right a t

/-- The same global polynomial evaluation on sections detects equality
on every open contained in the given Ferrers chart. -/
theorem orderedNestedLargerDeterminantDirectImagePolynomialEvaluation_app_injective
    (U : (nestedHilbertScheme K (k + 1) ((k + 1) + 1)).Opens)
    (hU : U ≤ (nestedChartToGlobal K D E (Nat.succ_pos k) (Nat.succ_pos (k + 1))).opensRange) :
    Function.Injective ((orderedNestedLargerDeterminantDirectImagePolynomialEvaluation K k (v)).app U) := by
  let j := nestedChartToGlobal K D E (Nat.succ_pos k) (Nat.succ_pos (k + 1))
  let e := orderedNestedLargerDeterminantDirectImagePolynomialEvaluation K k (v)
  let a := (Scheme.Modules.restrictFunctor j).map e
  let W := j ⁻¹ᵁ U
  have hIsoOpen := orderedNestedLargerDeterminantDirectImagePolynomialEvaluation_restrict_isIso K k D E
  have hV : IsIso (a.app W) := (Scheme.Modules.Hom.isIso_iff_isIso_app.mp hIsoOpen) W
  change IsIso (e.app (j ''ᵁ W)) at hV
  have hUV : j ''ᵁ W = U := (j.image_preimage_eq_opensRange_inf U).trans (inf_eq_right.mpr hU)
  rw [hUV] at hV
  exact (ConcreteCategory.bijective_of_isIso (e.app U)).injective

end QtSelection.Geometry.MonomialChart.Atlas
