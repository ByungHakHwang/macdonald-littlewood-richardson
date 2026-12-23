import QtSelection.Geometry.Character.PointTorCoefficientAction
import QtSelection.Geometry.Character.PointTorResolutionAction

/-!
# Recovering the ordinary point Tor action by restriction of scalars
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct ChangeOfRings

namespace QtSelection.Geometry.Koszul

open Character

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000

variable {R A : Type u} [CommRing R] [CommRing A]
variable (k : R →+* A) (σ : R ≃+* R) (hk : ∀ r, k (σ r) = k r)

private abbrev nativeActionExtend (k : R →+* A) : ModuleCat.{u} R ⥤ ModuleCat.{u} A :=
  ModuleCat.extendScalars k

private abbrev nativeActionRestrict (k : R →+* A) : ModuleCat.{u} A ⥤ ModuleCat.{u} R :=
  ModuleCat.restrictScalars k

local notation "F" => nativeActionExtend k
local notation "G" => nativeActionRestrict k
local notation "T" => nativeActionRestrict σ.toRingHom
local notation "shape" => ComplexShape.down ℕ

local instance nativeActionExtendAdditive : (F).Additive := by
  let : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact Functor.additive_of_preservesBinaryBiproducts F

/-- On all pure tensors, removing the scalar twist fixes both the coefficient
and the underlying point vector. -/
theorem pointCoefficientTwistIso_hom_app_tmul (M : ModuleCat.{u} R) (x : A) (z : (T).obj M) :
    (pointCoefficientTwistIso k σ hk).hom.app M (x ⊗ₜ[R,k] z) =
      x ⊗ₜ[R,k] (show M from z) := by
  let e := (pointCoefficientTwistIso k σ hk).hom.app M
  let z₀ : (F).obj ((T).obj M) := (1 : A) ⊗ₜ[R,k] z
  let z₁ : (F).obj M := (1 : A) ⊗ₜ[R,k] (show M from z)
  have hh : e z₀ = z₁ := pointCoefficientTwistIso_hom_app_one_tmul k σ hk M z
  have h₀ : x • z₀ = x ⊗ₜ[R,k] z :=
    (ModuleCat.ExtendScalars.smul_tmul k x 1 z).trans (congrArg (fun a : A ↦ a ⊗ₜ[R,k] z) (mul_one x))
  have h₁ : x • z₁ = x ⊗ₜ[R,k] (show M from z) :=
    (ModuleCat.ExtendScalars.smul_tmul k x 1 (show M from z)).trans
      (congrArg (fun a : A ↦ a ⊗ₜ[R,k] (show M from z)) (mul_one x))
  exact (congrArg e h₀.symm).trans ((e.hom.map_smul x z₀).trans ((congrArg (x • ·) hh).trans h₁))

set_option maxHeartbeats 1900000 in
/-- The coefficient-linear point Tor action pulls back to the usual action
on Tor in the base module category. -/
@[reassoc]
theorem torPointRestrictIso_semilinear {M : ModuleCat.{u} R} (v : M ⟶ (T).obj M) (d : ℕ) :
    let : Algebra R A := k.toAlgebra
    pointTorSemilinearAction A σ hk v d ≫ (torPointRestrictIso k d).hom.app M =
      (torPointRestrictIso k d).hom.app M ≫ (G).map (pointTorOverSemilinearAction k σ hk v d) := by
  let : Algebra R A := k.toAlgebra
  dsimp only
  let P := projectiveResolution M
  let Q := (T).mapProjectiveResolution P
  let φ : P.complex ⟶ ((T).mapHomologicalComplex shape).obj P.complex :=
    ProjectiveResolution.lift v P Q
  have hφ : φ.f 0 ≫ (T).map (P.π.f 0) = P.π.f 0 ≫ v := by
    have hLift := ProjectiveResolution.lift_commutes_zero v P Q
    rw [show Q.π.f 0 = (T).map (P.π.f 0) from mapProjectiveResolution_π_f_zero T P] at hLift
    exact hLift
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) shape d
  let H' := HomologicalComplex.homologyFunctor (ModuleCat.{u} A) shape d
  let a := pointTensorResolutionAction A σ hk P φ
  let a' := pointCoefficientTensorAction k σ hk P φ
  let C := ((F).mapHomologicalComplex shape).obj P.complex
  let δ := ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) shape).symm).app P.complex
  let η := (homologyPostcompIso G d).hom.app C
  let cmp := (postcompHomologyIso F G d).hom.app P.complex
  have hCmp : cmp = H.map δ.hom ≫ η := by
    simp only [cmp, postcompHomologyIso, Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
      Category.id_comp]
    rfl
  have hChain : a ≫ δ.hom = δ.hom ≫ ((G).mapHomologicalComplex shape).map a' := by
    apply HomologicalComplex.hom_ext
    intro j
    simp only [HomologicalComplex.comp_f]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x z
    change x ⊗ₜ[R] (show P.complex.X j from φ.f j z) =
      (pointCoefficientTwistIso k σ hk).hom.app (P.complex.X j) (x ⊗ₜ[R,k] (φ.f j z))
    exact (pointCoefficientTwistIso_hom_app_tmul k σ hk (P.complex.X j) x (φ.f j z)).symm
  have hHom : H.map a ≫ cmp = cmp ≫ (G).map (H'.map a') := by
    have hn : H.map (((G).mapHomologicalComplex shape).map a') ≫ η = η ≫ (G).map (H'.map a') :=
      (homologyPostcompIso G d).hom.naturality a'
    rw [hCmp, ← Category.assoc, ← H.map_comp, hChain, H.map_comp, Category.assoc, hn, Category.assoc]
  let act := pointTorSemilinearAction A σ hk v d
  let act' := (G).map (pointTorOverSemilinearAction k σ hk v d)
  let c := (torPointRestrictIso k d).hom.app M
  let e := (P.isoLeftDerivedObj (tensorLeft (ModuleCat.of R A)) d).hom
  let e' := (G).map (P.isoLeftDerivedObj F d).hom
  have h₁ : act ≫ e = e ≫ H.map a := pointTorSemilinearAction_eq_homologyMap A σ hk P v φ hφ d
  have h₂ : act' ≫ e' = e' ≫ (G).map (H'.map a') := by
    rw [← (G).map_comp, ← (G).map_comp]
    exact congrArg (G).map (pointTorOverSemilinearAction_isoLeftDerivedObj k σ hk P v φ hφ d)
  have h₃ : c ≫ e' = e ≫ cmp := leftDerivedPostcompIso_hom_comp F G P d
  have : Mono e' := inferInstanceAs (Mono ((G).map (P.isoLeftDerivedObj F d).hom))
  change act ≫ c = c ≫ act'
  apply (cancel_mono e').mp
  calc
    (act ≫ c) ≫ e' = (act ≫ e) ≫ cmp := by rw [Category.assoc, h₃, Category.assoc]
    _ = e ≫ (H.map a ≫ cmp) := by rw [h₁, Category.assoc]
    _ = (c ≫ e') ≫ (G).map (H'.map a') := by rw [hHom, h₃, Category.assoc]
    _ = (c ≫ act') ≫ e' := by simp only [Category.assoc, h₂]

end QtSelection.Geometry.Koszul
