import QtSelection.Geometry.Canonical.AffineCoinduction
import QtSelection.Geometry.Character.ProjectivePairingBaseChange
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Base change of affine relative duals

The dual of a finite projective algebra commutes with arbitrary coefficient
extension as a module over the extended algebra. If the relative dual is
finite flat of rank one, its extension to a local algebra is free of rank one.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

open Column

variable (R A C : Type*) [CommRing R] [CommRing A] [CommRing C]
  [Algebra R A] [Algebra R C]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

local notation "D" => affineAlgebraDual R A
local notation "Q" => C ⊗[R] A
local notation "D'" => affineAlgebraDual C (C ⊗[R] A)

local instance : Module A D' := Module.compHom D' (algebraMap A Q)

local instance : IsScalarTower A Q D' where
  smul_assoc a q f := by
    change (a • q) • f = algebraMap A Q a • (q • f)
    rw [Algebra.smul_def, mul_smul]

private def extendFunctional (τ : D) : D' :=
  (AffineCoinduced.linearEquiv C Q C).symm (Module.Dual.baseChange C τ.eval)

private theorem extendFunctional_eval (τ : D) (q : Q) :
    (extendFunctional R A C τ).eval q = (Module.Dual.baseChange C τ.eval) q :=
  DFunLike.congr_fun ((AffineCoinduced.linearEquiv C Q C).apply_symm_apply _) q

/-- Coefficient extension of a functional respects the multiplication action
of the original algebra. -/
def affineAlgebraDualBaseChange : D →ₗ[A] D' where
  toFun := extendFunctional R A C
  map_add' τ σ := by
    apply AffineCoinduced.ext
    intro q
    change (extendFunctional R A C (τ + σ)).eval q =
      (extendFunctional R A C τ).eval q + (extendFunctional R A C σ).eval q
    have hadd : (τ + σ).eval = τ.eval + σ.eval :=
      (AffineCoinduced.linearEquiv R A R).map_add τ σ
    rw [extendFunctional_eval, extendFunctional_eval, extendFunctional_eval, hadd, map_add,
      LinearMap.add_apply]
  map_smul' a τ := by
    change extendFunctional R A C (a • τ) = algebraMap A Q a • extendFunctional R A C τ
    apply (AffineCoinduced.linearEquiv C Q C).injective
    apply (TensorProduct.isBaseChange R A C).algHom_ext
    intro b
    change (extendFunctional R A C (a • τ)).eval (1 ⊗ₜ[R] b) =
      (algebraMap A Q a • extendFunctional R A C τ).eval (1 ⊗ₜ[R] b)
    rw [AffineCoinduced.eval_smul, Algebra.TensorProduct.right_algebraMap_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, extendFunctional_eval,
      extendFunctional_eval, Module.Dual.baseChange_apply_tmul,
      Module.Dual.baseChange_apply_tmul, AffineCoinduced.eval_smul]

@[simp]
theorem affineAlgebraDualBaseChange_eval (τ : D) (q : Q) :
    (affineAlgebraDualBaseChange R A C τ).eval q = (Module.Dual.baseChange C τ.eval) q :=
  extendFunctional_eval R A C τ q

variable [Module.Projective R A] [Module.Finite R A]

/-- The relative dual commutes with coefficient extension, including its
module structure over the extended algebra. -/
theorem affineAlgebraDual_isBaseChange : IsBaseChange Q (affineAlgebraDualBaseChange R A C) := by
  let j := affineAlgebraDualBaseChange R A C
  let e := Algebra.IsPushout.cancelBaseChange R C A Q D
  let v := (AffineCoinduced.linearEquiv R A R).baseChange R C D (Module.Dual R A)
  let d := LinearEquiv.ofBijective (Character.dualBaseChangeMap (R := R) C A)
    (Character.dualBaseChangeMap_bijective_projective (R := R) C A)
  let l := (e.trans v).trans d
  let k := (AffineCoinduced.linearEquiv C Q C).symm
  have h : (j.liftBaseChange Q).restrictScalars C =
      ((l.trans k).toLinearMap : Q ⊗[A] D →ₗ[C] D') := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := e.symm.surjective x
    have hm : ((j.liftBaseChange Q).restrictScalars C).comp e.symm.toLinearMap =
        ((v.trans d).trans k).toLinearMap := by
      apply (TensorProduct.isBaseChange R D C).algHom_ext
      intro τ
      change j.liftBaseChange Q (e.symm (1 ⊗ₜ[R] τ)) = k (d (v (1 ⊗ₜ[R] τ)))
      rw [Algebra.IsPushout.cancelBaseChange_symm_tmul, map_one, LinearMap.liftBaseChange_tmul,
        one_smul, LinearEquiv.baseChange_tmul]
      apply (AffineCoinduced.linearEquiv C Q C).injective
      change (j τ).eval = (AffineCoinduced.linearEquiv C Q C) (k (d (1 ⊗ₜ[R] τ.eval)))
      rw [LinearEquiv.apply_symm_apply]
      change (j τ).eval = (Character.dualBaseChangeMap (R := R) C A) (1 ⊗ₜ[R] τ.eval)
      rw [Character.dualBaseChangeMap, LinearMap.liftBaseChange_tmul, one_smul]
      exact LinearMap.ext (affineAlgebraDualBaseChange_eval R A C τ)
    exact (LinearMap.congr_fun hm y).trans (by simp [l])
  have hBij : Function.Bijective (j.liftBaseChange Q) := by
    change Function.Bijective ((j.liftBaseChange Q).restrictScalars C)
    rw [h]
    exact (l.trans k).bijective
  apply IsBaseChange.of_equiv (LinearEquiv.ofBijective (j.liftBaseChange Q) hBij)
  intro τ
  exact (LinearMap.liftBaseChange_tmul Q j (1 : Q) τ).trans (one_smul _ _)

/-- The rank-one hypothesis is needed only at the contraction of the
closed point of the extended local algebra. -/
theorem affineAlgebraDual_nonempty_equiv_of_local_baseChange [IsLocalRing Q]
    [Module.Finite A D] [Module.Flat A D]
    (hrank : Module.rankAtStalk D ((IsLocalRing.closedPoint Q).comap (algebraMap A Q)) = 1) :
    Nonempty (Q ≃ₗ[Q] D') := by
  let ibc := affineAlgebraDual_isBaseChange R A C
  let : Module.Finite Q D' := Module.Finite.equiv ibc.equiv
  let : Module.Flat Q D' := Module.Flat.of_linearEquiv ibc.equiv.symm
  let : Module.Free Q D' := Module.free_of_flat_of_isLocalRing
  apply Module.nonempty_linearEquiv_of_finrank_eq_one
  calc
    Module.finrank Q D' = Module.rankAtStalk D' (IsLocalRing.closedPoint Q) := by simp
    _ = Module.rankAtStalk D ((IsLocalRing.closedPoint Q).comap (algebraMap A Q)) :=
      Module.rankAtStalk_isBaseChange ibc _
    _ = 1 := hrank

omit [Module.Projective R A] [Module.Finite R A] in
/-- A trivialization of the relative dual supplies a perfect product
functional by evaluating the image of the unit. -/
theorem splittingProductPairing_bijective_of_affineAlgebraDual_equiv (e : A ≃ₗ[A] D) :
    Function.Bijective (splittingProductPairing (e 1).eval) := by
  have he : ⇑(splittingProductPairing (e 1).eval) =
      fun x ↦ (AffineCoinduced.linearEquiv R A R) (e x) := by
    funext x
    apply LinearMap.ext
    intro y
    have hx : e x = x • e 1 := by
      simpa only [smul_eq_mul, mul_one] using (e.map_smul x (1 : A))
    rw [splittingProductPairing_apply]
    exact (AffineCoinduced.eval_smul x (e 1) y).symm.trans (congrArg (fun f : D ↦ f.eval y) hx).symm
  rw [he]
  exact (AffineCoinduced.linearEquiv R A R).bijective.comp e.bijective

omit [Module.Projective R A] [Module.Finite R A] in
/-- A perfect product pairing trivializes the relative dual over the
algebra itself. -/
def affineAlgebraDualEquivOfPerfectPairing (τ : A →ₗ[R] R)
    (hτ : Function.Bijective (splittingProductPairing τ)) : A ≃ₗ[A] D := by
  let j : A →ₗ[A] D := AffineCoinduced.coinduce τ
  let l := AffineCoinduced.linearEquiv R A R
  have hj : ⇑j = ⇑l.symm ∘ ⇑(splittingProductPairing τ) := by
    funext x
    apply l.injective
    apply LinearMap.ext
    intro y
    change (j x).eval y = (l (l.symm (splittingProductPairing τ x))) y
    rw [LinearEquiv.apply_symm_apply, splittingProductPairing_apply]
    change τ (y * x) = τ (x * y)
    rw [mul_comm]
  exact LinearEquiv.ofBijective j (hj.symm ▸ l.symm.bijective.comp hτ)

end QtSelection.Geometry.Canonical
