import QtSelection.Geometry.Canonical.AffineDeterminantEvaluationOnSections
import QtSelection.Geometry.Canonical.SchemeModulePullbackOpenSquareSection
import QtSelection.Geometry.Canonical.TildeAffineOpenRestrictionUnit

/-!
# Native determinant sections after restriction to an affine ordered overlap
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped ChangeOfRings TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false

set_option hygiene false
local notation "Z" => Spec (CommRingCat.of B)
local notation "b" => Spec.algebraMap R A
local notation "q" => Spec.algebraMap A B
local notation "P" => (Scheme.Modules.pullback (b)).obj (tilde H)
local notation "M" => ModuleCat.of A (A ⊗[R] H)
local notation "N" => ModuleCat.of B (B ⊗[T] H')
local notation "W" => q ''ᵁ (⊤ : (Z).Opens)
set_option hygiene true

variable (R A T B : Type u) [CommRing R] [CommRing A] [CommRing T] [CommRing B]
  [Algebra R A] [Algebra R T] [Algebra A B] [Algebra T B] [Algebra R B]
  [IsScalarTower R A B] [IsScalarTower R T B]
  (H : ModuleCat.{u} R) (H' : ModuleCat.{u} T) (d : T ⊗[R] H ≃ₗ[T] H')

/-- Reassociate the two extensions of the larger determinant to the
common coefficient ring of the ordered affine overlap. -/
def affineDeterminantTensorCoefficientEquiv :
    B ⊗[A] (A ⊗[R] H) ≃ₗ[B] B ⊗[T] H' :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B H).trans
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange R T B B H).symm.trans
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) d))

local notation "l" => affineDeterminantTensorCoefficientEquiv R A T B H H' d

/-- The actual coefficient extension on a simple determinant tensor. -/
theorem affineDeterminantTensorCoefficientEquiv_one_tmul (a : A) (h : H) :
    (l) ((1 : B) ⊗ₜ[A] (a ⊗ₜ[R] h)) =
      algebraMap A B a ⊗ₜ[T] d ((1 : T) ⊗ₜ[R] h) := by
  simp only [affineDeterminantTensorCoefficientEquiv, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, Algebra.smul_def, mul_one]

variable [IsOpenImmersion (Spec.algebraMap A B)]

/-- Restriction of the pulled-back determinant to the smaller ordered
affine chart is the associated determinant with its new coefficients. -/
def affineDeterminantPullbackOpenRestrictionIso :
    (P).restrict (q) ≅ tilde (N) :=
  (Scheme.Modules.restrictFunctor (q)).mapIso (affineDeterminantPullbackTildeIso R A H) ≪≫
    tildeAffineOpenRestrictionIso (CommRingCat.ofHom (algebraMap A B)) (M) ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (extendScalarsAlongAlgebraMapIso A B (M) ≪≫ (l).toModuleIso)

local notation "e" => affineDeterminantPullbackOpenRestrictionIso R A T B H H' d

/-- The native generator of the ordered determinant restricted to
the smaller affine chart has the tensor coefficient from scalar extension. -/
theorem affineDeterminantPullbackOpenRestrictionIso_hom_top_native
    (z : M) :
    (e).hom.app ⊤ ((affineDeterminantPullbackTildeIso R A H).inv.app (W)
      (tilde.toOpen (R := CommRingCat.of A) (M) (W) z)) =
    tilde.toOpen (R := CommRingCat.of B) (N) ⊤ ((l) ((1 : B) ⊗ₜ[A] z)) := by
  let p := affineDeterminantPullbackTildeIso R A H
  let f := CommRingCat.ofHom (algebraMap A B)
  let a := tildeAffineOpenRestrictionIso f (M)
  let t := extendScalarsAlongAlgebraMapIso A B (M) ≪≫ (l).toModuleIso
  let x := tilde.toOpen (R := CommRingCat.of A) (M) (W) z
  let y := (p).inv.app (W) x
  have hP : p.hom.app (W) y = x := congr($(p.inv_hom_id).app (W) x)
  have hA := tildeAffineOpenRestrictionIso_hom_top_toOpen f (M) z
  have hT := tilde_map_app_toOpen (R := CommRingCat.of B) t.hom ⊤
    ((1 : B) ⊗ₜ[A,f.hom] z)
  change ((tilde.functor (CommRingCat.of B)).map t.hom).app ⊤
    (a.hom.app ⊤ (p.hom.app (W) y)) = _
  exact (congrArg (((tilde.functor (CommRingCat.of B)).map t.hom).app ⊤)
    ((congrArg (a.hom.app ⊤) hP).trans hA)).trans (hT.trans (by rfl))

end QtSelection.Geometry.Canonical
