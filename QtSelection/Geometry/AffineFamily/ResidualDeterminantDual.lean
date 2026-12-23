import QtSelection.Algebra.DualProjectiveBaseChange
import QtSelection.Algebra.SplitProjectiveDeterminantCoefficient
import QtSelection.Geometry.AffineFamily.ResidualKernelTensor
import QtSelection.Geometry.Canonical.AffineDualBaseChange

/-!
# Determinant lines for adjacent finite families
-/

noncomputable section

open Module QtSelection.Algebra
open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

variable {σ R : Type*} [CommRing R] {n : ℕ}
  (F : AffineFamily σ R n) (G : AffineFamily σ R (n + 1)) (h : G.ideal ≤ F.ideal)

local notation "Small" => MvPolynomial σ R ⧸ F.ideal
local notation "Large" => MvPolynomial σ R ⧸ G.ideal
local notation "Residual" => containmentKernel F G h
private abbrev containmentLinearMap := (containmentQuotient F G h).toLinearMap

local notation "π" => containmentLinearMap F G h

private theorem containmentExact : Function.Exact (Residual).subtype (π) := by
  rw [LinearMap.exact_iff]
  exact (Residual).range_subtype.symm

private def containmentSection : {s : Small →ₗ[R] Large // (π).comp s = LinearMap.id} := by
  let hs := (π).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (containmentQuotient_surjective F G h))
  exact ⟨hs.choose, hs.choose_spec⟩

private def containmentSplitOfSection
    (s : {s : Small →ₗ[R] Large // (π).comp s = LinearMap.id}) :
    Large ≃ₗ[R] Residual × Small :=
  ((containmentExact F G h).splitSurjectiveEquiv (Residual).subtype_injective s).val

private def determinantDegreeCongr {V : Type*} [AddCommGroup V] [Module R V]
    {a b : ℕ} (h : a = b) : (⋀[R]^a V) ≃ₗ[R] (⋀[R]^b V) := by
  subst b
  exact LinearEquiv.refl R _

/-- The residual kernel followed by the smaller family gives the determinant
line of the larger family. -/
def containmentDeterminantEquivOfSection
    (s : {s : Small →ₗ[R] Large // (π).comp s = LinearMap.id}) :
    Residual ⊗[R] (⋀[R]^n Small) ≃ₗ[R] (⋀[R]^(n + 1) Large) :=
  (TensorProduct.congr (exteriorPower.oneEquiv R Residual).symm (LinearEquiv.refl R _)).trans
    ((splitProjectiveDeterminantEquiv (containmentSplitOfSection F G h s)
      (containmentKernel_rankAtStalk F G h) F.rankAtStalk_eq).trans
      (determinantDegreeCongr (Nat.add_comm 1 n)))

/-- The determinant of the containment sequence, in residual-first order. -/
def containmentDeterminantEquiv : Residual ⊗[R] (⋀[R]^n Small) ≃ₗ[R] (⋀[R]^(n + 1) Large) :=
  containmentDeterminantEquivOfSection F G h (containmentSection F G h)

/-- The dual determinant of the larger family is the tensor product of
its residual line dual and the dual determinant of the smaller family. -/
def containmentDeterminantDualEquiv :
    Module.Dual R (⋀[R]^(n + 1) Large) ≃ₗ[R]
      Module.Dual R Residual ⊗[R] Module.Dual R (⋀[R]^n Small) :=
  (containmentDeterminantEquiv F G h).dualMap.trans tensorProductDualEquiv.symm

section Coefficient

variable {T : Type*} [CommRing T] [Algebra R T]

local notation "F'" => F.baseChange (algebraMap R T)
local notation "G'" => G.baseChange (algebraMap R T)
local notation "h'" => baseChange_ideal_le F G h (algebraMap R T)

private theorem determinantDegreeCongr_coefficient {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [Module T W] [IsScalarTower R T W]
    {a b : ℕ} (e : a = b) (u : V →ₗ[R] W) (x : ⋀[R]^a V) :
    determinantDegreeCongr (R := T) e (exteriorCoefficientMap (A := T) a u x) =
      exteriorCoefficientMap (A := T) b u (determinantDegreeCongr (R := R) e x) := by
  subst b
  rfl

private theorem exteriorOneInverse_coefficient {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [Module T W] [IsScalarTower R T W]
    (u : V →ₗ[R] W) (x : V) :
    exteriorCoefficientMap (A := T) 1 u ((exteriorPower.oneEquiv R V).symm x) =
      (exteriorPower.oneEquiv T W).symm (u x) := by
  have hx : (exteriorPower.oneEquiv R V).symm x = exteriorPower.ιMulti R 1 (fun _ ↦ x) := by
    apply (exteriorPower.oneEquiv R V).injective
    rw [LinearEquiv.apply_symm_apply, exteriorPower.oneEquiv_ιMulti]
  rw [hx, exteriorCoefficientMap_ιMulti]
  apply (exteriorPower.oneEquiv T W).injective
  rw [LinearEquiv.apply_symm_apply, exteriorPower.oneEquiv_ιMulti]
  rfl

/-- The determinant identification of adjacent families commutes with
coefficient extension on the actual quotient algebras and residual kernel. -/
theorem containmentDeterminantEquiv_coefficient_tmul
    (x : Residual) (y : ⋀[R]^n Small) :
    containmentDeterminantEquiv F' G' h'
        (containmentKernelCoefficientMap (T := T) F G h x ⊗ₜ[T]
          exteriorCoefficientMap (A := T) n (familyQuotientCoefficientMap F) y) =
      exteriorCoefficientMap (A := T) (n + 1) (familyQuotientCoefficientMap G)
        (containmentDeterminantEquiv F G h (x ⊗ₜ[R] y)) := by
  let u := containmentKernelCoefficientMap (T := T) F G h
  let v := familyQuotientCoefficientMap (T := T) F
  let f := familyQuotientCoefficientMap (T := T) G
  let s := containmentSection F G h
  let t := containmentSection F' G' h'
  let e := (containmentExact F G h).splitSurjectiveEquiv (Residual).subtype_injective s
  let e' := (containmentExact F' G' h').splitSurjectiveEquiv (containmentKernel F' G' h').subtype_injective t
  have he (z : Residual) : f (e.val.symm (z, 0)) = e'.val.symm (u z, 0) := by
    rw [← show z.val = e.val.symm (z, 0) from LinearMap.congr_fun e.property.1 z,
      ← show (u z).val = e'.val.symm (u z, 0) from LinearMap.congr_fun e'.property.1 (u z)]
    exact (containmentKernelCoefficientMap_val F G h z).symm
  have hp (z : Large) : v (e.val z).2 = (e'.val (f z)).2 := by
    rw [← show containmentQuotient F G h z = (e.val z).2 from LinearMap.congr_fun e.property.2 z,
      ← show containmentQuotient F' G' h' (f z) = (e'.val (f z)).2 from LinearMap.congr_fun e'.property.2 (f z)]
    exact familyQuotientCoefficientMap_containmentQuotient F G h z
  have hEq := splitProjectiveDeterminantEquiv_coefficient_of_exact e.val e'.val
    (containmentKernel_rankAtStalk F G h) F.rankAtStalk_eq
    (containmentKernel_rankAtStalk F' G' h') (F').rankAtStalk_eq u f v
    (containmentKernelCoefficientMap_isBaseChange T F G h)
    (familyQuotientCoefficientMap_isBaseChange T G) (familyQuotientCoefficientMap_isBaseChange T F)
    he hp ((exteriorPower.oneEquiv R Residual).symm x ⊗ₜ[R] y)
  have hx := congrArg (· ⊗ₜ[T] exteriorCoefficientMap (A := T) n v y) (exteriorOneInverse_coefficient (T := T) u x)
  refine (congrArg (fun z ↦ determinantDegreeCongr (R := T) (Nat.add_comm 1 n)
    (splitProjectiveDeterminantEquiv e'.val (containmentKernel_rankAtStalk F' G' h') (F').rankAtStalk_eq z))
    (hx.symm.trans (tensorCoefficientMap_tmul _ _ _ _).symm)).trans ?_
  exact (congrArg (determinantDegreeCongr (R := T) (Nat.add_comm 1 n)) hEq).trans
    (determinantDegreeCongr_coefficient (Nat.add_comm 1 n) f _)

end Coefficient

variable (A : Type*) [CommRing A] [Algebra R A]

/-- The canonical module of a smooth nested chart and the relative dual
of its finite ordered cover combine into the larger determinant dual. -/
def containmentDeterminantDualEquiv_of_orderedDual
    (e : A ⊗[R] Module.Dual R (⋀[R]^n Small) ≃ₗ[A] Canonical.affineAlgebraDual R A) :
    (A ⊗[R] Module.Dual R (⋀[R]^(n + 1) Large)) ≃ₗ[A]
      (A ⊗[R] Module.Dual R Residual) ⊗[A] Canonical.affineAlgebraDual R A :=
  ((containmentDeterminantDualEquiv F G h).baseChange R A _ _).trans
    ((TensorProduct.AlgebraTensorModule.distribBaseChange R A _ _).trans
      (TensorProduct.congr (LinearEquiv.refl A _) e))

section BaseChange

variable {B C : Type*} [CommRing B] [CommRing C] [Algebra B R] [Algebra B C]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

local notation "Ordered" => R ⊗[B] C

/-- Base change and reclassification of the smaller determinant dual. -/
def containmentSmallerChartCoefficientDualEquiv
    (F₀ : AffineFamily σ B n) (hF : F₀.baseChange (algebraMap B R) = F) :
    (R ⊗[B] Module.Dual B (⋀[B]^n (MvPolynomial σ B ⧸ F₀.ideal))) ≃ₗ[R]
      Module.Dual R (⋀[R]^n Small) := by
  let Small₀ := MvPolynomial σ B ⧸ F₀.ideal
  let Det₀ := ⋀[B]^n Small₀
  let : Module.Projective B Det₀ := exteriorPower_projective_of_finite_projective B Small₀ n
  let q : R ⊗[B] Small₀ ≃ₗ[R] Small :=
    (familyQuotientCoefficientMap_isBaseChange R F₀).equiv.trans
      (Ideal.quotientEquivAlgOfEq R (congrArg AffineFamily.ideal hF)).toLinearEquiv
  let d : R ⊗[B] Det₀ ≃ₗ[R] ⋀[R]^n Small :=
    (exteriorPowerBaseChange B R Small₀ n).trans (exteriorMapEquiv n q)
  exact (moduleDualBaseChangeProjective B R Det₀).trans d.symm.dualMap

/-- The relative dual of the smaller ordered chart after scalar extension
to the nested chart. -/
def containmentSmallerChartDualEquiv
    (F₀ : AffineFamily σ B n) (hF : F₀.baseChange (algebraMap B R) = F)
    [Module.Projective B C] [Module.Finite B C]
    (e : C ⊗[B] Module.Dual B (⋀[B]^n (MvPolynomial σ B ⧸ F₀.ideal))
      ≃ₗ[C] Canonical.affineAlgebraDual B C) :
    (Ordered ⊗[R] Module.Dual R (⋀[R]^n Small)) ≃ₗ[Ordered]
      Canonical.affineAlgebraDual R Ordered := by
  let Dual₀ := Module.Dual B (⋀[B]^n (MvPolynomial σ B ⧸ F₀.ideal))
  let dDual := containmentSmallerChartCoefficientDualEquiv F F₀ hF
  let changeTower : Ordered ⊗[R] (R ⊗[B] Dual₀) ≃ₗ[Ordered] Ordered ⊗[C] (C ⊗[B] Dual₀) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange B R Ordered Ordered Dual₀).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange B C Ordered Ordered Dual₀).symm
  let : Module C (Canonical.affineAlgebraDual R Ordered) :=
    Module.compHom _ (algebraMap C Ordered)
  let : IsScalarTower C Ordered (Canonical.affineAlgebraDual R Ordered) :=
    ⟨fun c a x ↦ by
      change (c • a) • x = algebraMap C Ordered c • (a • x)
      rw [Algebra.smul_def, mul_smul]⟩
  exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl Ordered Ordered) dDual.symm).trans
    (changeTower.trans (e.baseChange C Ordered _ _ |>.trans
      (Canonical.affineAlgebraDual_isBaseChange B C R).equiv))

/-- A coefficient-extended determinant functional evaluates on a pure
element of the ordered chart by extension of the original relative dual. -/
theorem containmentSmallerChartDualEquiv_eval_tmul
    (F₀ : AffineFamily σ B n) (hF : F₀.baseChange (algebraMap B R) = F)
    [Module.Projective B C] [Module.Finite B C]
    (e : C ⊗[B] Module.Dual B (⋀[B]^n (MvPolynomial σ B ⧸ F₀.ideal))
      ≃ₗ[C] Canonical.affineAlgebraDual B C)
    (ℓ : Module.Dual B (⋀[B]^n (MvPolynomial σ B ⧸ F₀.ideal))) (r : R) (c : C) :
    (containmentSmallerChartDualEquiv F F₀ hF e
      ((1 : Ordered) ⊗ₜ[R] containmentSmallerChartCoefficientDualEquiv F F₀ hF ((1 : R) ⊗ₜ[B] ℓ))).eval
      (r ⊗ₜ[B] c) = r * algebraMap B R ((e ((1 : C) ⊗ₜ[B] ℓ)).eval c) := by
  simp only [containmentSmallerChartDualEquiv, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearEquiv.baseChange_tmul,
    IsBaseChange.equiv_tmul, Canonical.affineAlgebraDualBaseChange_eval, Module.Dual.baseChange_apply_tmul]
  rw [Algebra.smul_def, mul_comm]

/-- The finite base change of the shorter relative dual and the residual
dual give the larger determinant dual. -/
def containmentDeterminantDualEquiv_of_smaller_chart
    (F₀ : AffineFamily σ B n) (hF : F₀.baseChange (algebraMap B R) = F)
    [Module.Projective B C] [Module.Finite B C]
    (e : C ⊗[B] Module.Dual B (⋀[B]^n (MvPolynomial σ B ⧸ F₀.ideal))
      ≃ₗ[C] Canonical.affineAlgebraDual B C) :
    (Ordered ⊗[R] Module.Dual R (⋀[R]^(n + 1) Large)) ≃ₗ[Ordered]
      (Ordered ⊗[R] Module.Dual R Residual) ⊗[Ordered] Canonical.affineAlgebraDual R Ordered :=
  containmentDeterminantDualEquiv_of_orderedDual F G h Ordered (containmentSmallerChartDualEquiv F F₀ hF e)

end BaseChange

end QtSelection.Geometry.AffineFamily
