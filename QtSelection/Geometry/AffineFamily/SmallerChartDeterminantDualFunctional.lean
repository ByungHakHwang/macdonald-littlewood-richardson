import QtSelection.Geometry.AffineFamily.ResidualDeterminantDual

/-!
# The intrinsic determinant functional of the smaller ordered chart
-/

noncomputable section

open Module QtSelection.Algebra
open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

open Canonical


variable {σ B C R : Type*} [CommRing B] [CommRing C] [CommRing R]
  [Algebra B R] [Algebra B C] {n : ℕ}
  (F₀ : AffineFamily σ B n) (F : AffineFamily σ R n)
  (hF : F₀.baseChange (algebraMap B R) = F)

attribute [local instance] Algebra.TensorProduct.rightAlgebra

local notation "Alt₀" => ⋀[B]^n (MvPolynomial σ B ⧸ F₀.ideal)
local notation "Alt" => ⋀[R]^n (MvPolynomial σ R ⧸ F.ideal)
local notation "O" => R ⊗[B] C

/-- The native determinant coefficient change used by the smaller chart. -/
def containmentSmallerChartDeterminantEquiv :
    (R ⊗[B] Alt₀) ≃ₗ[R] Alt := by
  let Small₀ := MvPolynomial σ B ⧸ F₀.ideal
  let q : (R ⊗[B] Small₀) ≃ₗ[R] (MvPolynomial σ R ⧸ F.ideal) :=
    (familyQuotientCoefficientMap_isBaseChange R F₀).equiv.trans
      (Ideal.quotientEquivAlgOfEq R (congrArg AffineFamily.ideal hF)).toLinearEquiv
  exact (exteriorPowerBaseChange B R Small₀ n).trans (exteriorMapEquiv n q)

/-- The coefficient-extended determinant dual evaluates on transported
vectors as the ordinary extension of a linear functional. -/
theorem containmentSmallerChartCoefficientDualEquiv_eval_tmul
    (r s : R) (ℓ : Dual B Alt₀) (x : Alt₀) :
    containmentSmallerChartCoefficientDualEquiv F F₀ hF (r ⊗ₜ[B] ℓ)
      (containmentSmallerChartDeterminantEquiv F₀ F hF (s ⊗ₜ[B] x)) =
    (r * s) * algebraMap B R (ℓ x) := by
  let : Module.Projective B Alt₀ :=
    exteriorPower_projective_of_finite_projective B (MvPolynomial σ B ⧸ F₀.ideal) n
  let E := containmentSmallerChartDeterminantEquiv F₀ F hF
  let D := moduleDualBaseChangeProjective B R Alt₀
  change D (r ⊗ₜ[B] ℓ) (E.symm (E (s ⊗ₜ[B] x))) = _
  rw [LinearEquiv.symm_apply_apply, moduleDualBaseChangeProjective_tmul_tmul]

/-- The native coefficient map between the classified family quotients. -/
def containmentSmallerChartQuotientCoefficientMap :
    (MvPolynomial σ B ⧸ F₀.ideal) →ₗ[B] (MvPolynomial σ R ⧸ F.ideal) :=
  ((Ideal.quotientEquivAlgOfEq R (congrArg AffineFamily.ideal hF)).toLinearMap.restrictScalars B).comp
    (familyQuotientCoefficientMap (T := R) F₀)

/-- Extension of determinants agrees with the exterior action of the
coefficient map on the family quotients. -/
theorem containmentSmallerChartDeterminantEquiv_tmul_one (x : Alt₀) :
    containmentSmallerChartDeterminantEquiv F₀ F hF ((1 : R) ⊗ₜ[B] x) =
      exteriorCoefficientMap (A := R) n (containmentSmallerChartQuotientCoefficientMap F₀ F hF) x := by
  let e := containmentSmallerChartDeterminantEquiv F₀ F hF
  let m := containmentSmallerChartQuotientCoefficientMap F₀ F hF
  let L : Alt₀ →ₗ[B] Alt := e.toLinearMap.restrictScalars B ∘ₗ TensorProduct.mk B R (Alt₀) 1
  have hL : L = exteriorCoefficientMap (A := R) n m := by
    apply LinearMap.ext_on_range (exteriorPower.ιMulti_span B n (MvPolynomial σ B ⧸ F₀.ideal))
    intro v
    let q := (familyQuotientCoefficientMap_isBaseChange R F₀).equiv.trans
      (Ideal.quotientEquivAlgOfEq R (congrArg AffineFamily.ideal hF)).toLinearEquiv
    change (exteriorMapEquiv n q)
      (exteriorPowerBaseChange B R (MvPolynomial σ B ⧸ F₀.ideal) n
        ((1 : R) ⊗ₜ[B] exteriorPower.ιMulti B n v)) =
      exteriorCoefficientMap (A := R) n m (exteriorPower.ιMulti B n v)
    rw [exteriorPowerBaseChange_tmul_ιMulti, one_smul, exteriorCoefficientMap_ιMulti]
    have hq (i : Fin n) : q ((1 : R) ⊗ₜ[B] v i) = m (v i) := by
      change ((Ideal.quotientEquivAlgOfEq R (congrArg AffineFamily.ideal hF)).toLinearEquiv)
        ((familyQuotientCoefficientMap_isBaseChange R F₀).equiv ((1 : R) ⊗ₜ[B] v i)) = _
      rw [IsBaseChange.equiv_tmul, one_smul]
      rfl
    change exteriorPower.map n q.toLinearMap _ = _
    rw [exteriorPower.map_apply_ιMulti]
    exact congrArg (fun z : Fin n → MvPolynomial σ R ⧸ F.ideal ↦ exteriorPower.ιMulti R n z) (funext hq)
  exact LinearMap.congr_fun hL x

variable [Module.Projective B C] [Module.Finite B C]

/-- After changing coefficients, the old smaller ordered relative dual
evaluates by the corresponding transported determinant-valued functional. -/
theorem containmentSmallerChartDualEquiv_eval_of_functional
    (e : (C ⊗[B] Dual B Alt₀) ≃ₗ[C] affineAlgebraDual B C)
    (θ : C →ₗ[B] Alt₀)
    (he : ∀ ℓ : Dual B Alt₀, ∀ c : C, (e ((1 : C) ⊗ₜ[B] ℓ)).eval c = ℓ (θ c))
    (ℓ : Dual R Alt) (a : O) :
    (containmentSmallerChartDualEquiv F F₀ hF e ((1 : O) ⊗ₜ[R] ℓ)).eval a =
      ℓ (containmentSmallerChartDeterminantEquiv F₀ F hF (θ.baseChange R a)) := by
  let d := containmentSmallerChartCoefficientDualEquiv F F₀ hF
  let q := containmentSmallerChartDeterminantEquiv F₀ F hF
  let t := containmentSmallerChartDualEquiv F F₀ hF e
  let F₁ : Dual R Alt →ₗ[R] Dual R O :=
    (AffineCoinduced.linearEquiv R O R).toLinearMap ∘ₗ t.toLinearMap.restrictScalars R ∘ₗ
      TensorProduct.mk R O (Dual R Alt) 1
  let F₂ : Dual R Alt →ₗ[R] Dual R O := LinearMap.dualMap (q.toLinearMap ∘ₗ θ.baseChange R)
  let m : Dual B Alt₀ →ₗ[B] Dual R Alt :=
    d.toLinearMap.restrictScalars B ∘ₗ TensorProduct.mk B R (Dual B Alt₀) 1
  have hm : IsBaseChange R m := IsBaseChange.of_equiv d (fun _ ↦ rfl)
  have hF₁ : F₁ = F₂ := by
    apply hm.algHom_ext
    intro ℓ₀
    apply (TensorProduct.isBaseChange B C R).algHom_ext
    intro c
    change (t ((1 : O) ⊗ₜ[R] d ((1 : R) ⊗ₜ[B] ℓ₀))).eval ((1 : R) ⊗ₜ[B] c) =
      d ((1 : R) ⊗ₜ[B] ℓ₀) (q (θ.baseChange R ((1 : R) ⊗ₜ[B] c)))
    rw [LinearMap.baseChange_tmul]
    exact ((containmentSmallerChartDualEquiv_eval_tmul F F₀ hF e ℓ₀ 1 c).trans
      (congrArg (fun x : B ↦ (1 : R) * algebraMap B R x) (he ℓ₀ c))).trans
      (by simpa only [one_mul] using
        (containmentSmallerChartCoefficientDualEquiv_eval_tmul F₀ F hF 1 1 ℓ₀ (θ c)).symm)
  exact DFunLike.congr_fun (LinearMap.congr_fun hF₁ ℓ) a

end QtSelection.Geometry.AffineFamily
