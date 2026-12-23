import QtSelection.Geometry.Canonical.SchemeModuleDualHomAffineOpen
import QtSelection.Geometry.Canonical.SchemeModuleTensorUnit
import Mathlib.LinearAlgebra.Contraction

/-!
# Tensoring the internal dual of a finite locally free scheme module
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite PresheafOfModules TopologicalSpace
open scoped MonoidalCategory TensorProduct

namespace QtSelection.Geometry.Canonical

universe u v

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

local notation "O" => SheafOfModules.unit X.ringCatSheaf
local notation "D[" M "]" => schemeModuleInternalHom M (O)
local notation "S" => PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)

private def schemeModuleTensorLeftPresheafMap {A B : X.Modules} (f : A ⟶ B) (W : X.Modules) :
    schemeModuleTensorPresheaf A W ⟶ schemeModuleTensorPresheaf B W :=
  let F : X.Modules ⥤ PresheafOfModulesOfCommRing X.presheaf :=
    SheafOfModules.forget X.ringCatSheaf
  F.map f ▷ F.obj W

private theorem schemeModuleTensorLeftPresheafMap_tmul {A B : X.Modules}
    (f : A ⟶ B) (W : X.Modules) (U : X.Opensᵒᵖ) (a : A.val.obj U) (w : W.val.obj U) :
    (schemeModuleTensorLeftPresheafMap f W).app U (a ⊗ₜ[X.presheaf.obj U] w) =
      f.val.app U a ⊗ₜ[X.presheaf.obj U] w := rfl

/-- Tensoring a morphism with the identity of the right factor. -/
def schemeModuleTensorLeftMap {A B : X.Modules} (f : A ⟶ B) (W : X.Modules) :
    schemeModuleTensor A W ⟶ schemeModuleTensor B W :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (schemeModuleTensorLeftPresheafMap f W)

variable (M W : X.Modules)

private abbrev dualFamilyEval {U V : X.Opensᵒᵖ} (φ : (D[M]).val.obj U) (j : U ⟶ V)
    (x : M.val.obj V) : X.presheaf.obj V := φ.1 j x

private def dualTensorFamily (U : X.Opensᵒᵖ) (φ : (D[M]).val.obj U) (w : W.val.obj U) :
    (schemeModuleInternalHom M W).val.obj U :=
  ⟨fun V j ↦ (show M.val.obj V →ₗ[X.presheaf.obj V] X.presheaf.obj V from φ.1 j).smulRight
    (show W.val.obj V from W.val.map j w), by
    intro V Z j k m
    change W.val.map k (dualFamilyEval M φ j m • (show W.val.obj V from W.val.map j w)) =
      dualFamilyEval M φ (j ≫ k) (M.val.map k m) • (show W.val.obj Z from W.val.map (j ≫ k) w)
    rw [W.val.map_smul, W.val.map_comp_apply]
    exact congrArg (fun r : X.presheaf.obj Z ↦ r • (show W.val.obj Z from W.val.map k (W.val.map j w)))
      (φ.2 j k m)⟩

private def dualTensorPair (U : X.Opensᵒᵖ) :
    (D[M]).val.obj U →ₗ[X.presheaf.obj U] W.val.obj U →ₗ[X.presheaf.obj U]
      (schemeModuleInternalHom M W).val.obj U := by
  refine LinearMap.mk₂' _ _ (dualTensorFamily M W U) ?_ ?_ ?_ ?_
  · intro φ ψ w
    apply InternalHom.naturalFamilies_ext
    intro V j m
    change (dualFamilyEval M φ j m + dualFamilyEval M ψ j m) •
      (show W.val.obj V from W.val.map j w) = _
    exact add_smul _ _ _
  · intro r φ w
    apply InternalHom.naturalFamilies_ext
    intro V j m
    let z : W.val.obj V := W.val.map j w
    change (X.presheaf.map j r * dualFamilyEval M φ j m) • z =
      X.presheaf.map j r • (dualFamilyEval M φ j m • z)
    exact mul_smul _ _ _
  · intro φ w z
    apply InternalHom.naturalFamilies_ext
    intro V j m
    let r := dualFamilyEval M φ j m
    change r • (show W.val.obj V from W.val.map j (w + z)) =
      r • (show W.val.obj V from W.val.map j w) + r • (show W.val.obj V from W.val.map j z)
    rw [(W.val.map j).hom.map_add, smul_add]
  · intro r φ w
    apply InternalHom.naturalFamilies_ext
    intro V j m
    change dualFamilyEval M φ j m • (show W.val.obj V from W.val.map j (r • w)) =
      X.presheaf.map j r • (dualFamilyEval M φ j m • (show W.val.obj V from W.val.map j w))
    let s : X.presheaf.obj V := X.presheaf.map j r
    let z : W.val.obj V := W.val.map j w
    have hz : (show W.val.obj V from W.val.map j (r • w)) = s • z := W.val.map_smul j r w
    rw [hz]
    exact smul_comm (dualFamilyEval M φ j m) s z

private def dualTensorPresheafMap : schemeModuleTensorPresheaf (D[M]) W ⟶
    (schemeModuleInternalHom M W).val where
  app U := ModuleCat.ofHom
    (X := (schemeModuleTensorPresheaf (D[M]) W).obj U)
    (Y := (schemeModuleInternalHom M W).val.obj U)
    (TensorProduct.lift (dualTensorPair M W U))
  naturality {U V} i := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro φ w
    change TensorProduct.lift (dualTensorPair M W V)
        ((D[M]).val.map i φ ⊗ₜ[X.presheaf.obj V] W.val.map i w) =
      (schemeModuleInternalHom M W).val.map i (TensorProduct.lift (dualTensorPair M W U)
        (φ ⊗ₜ[X.presheaf.obj U] w))
    rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    apply InternalHom.naturalFamilies_ext
    intro Z j m
    change dualFamilyEval M φ (i ≫ j) m • (show W.val.obj Z from W.val.map j (W.val.map i w)) =
      dualFamilyEval M φ (i ≫ j) m • (show W.val.obj Z from W.val.map (i ≫ j) w)
    rw [W.val.map_comp_apply]

/-- The comparison from the tensor of the internal dual and a coefficient
module to internal Hom into that module. -/
def schemeModuleDualTensorInternalHomMap :
    schemeModuleTensor (D[M]) W ⟶ schemeModuleInternalHom M W :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm (dualTensorPresheafMap M W)

private theorem dualTensorInternalHomMap_homEquiv :
    (S).homEquiv (schemeModuleTensorPresheaf (D[M]) W) (schemeModuleInternalHom M W)
      (schemeModuleDualTensorInternalHomMap M W) = dualTensorPresheafMap M W := by
  let P := schemeModuleTensorPresheaf (D[M]) W
  let N := schemeModuleInternalHom M W
  let E := PresheafOfModules.sheafificationHomEquiv («P» := P) (F := N) (𝟙 X.ringCatSheaf.obj)
  have h : E (schemeModuleDualTensorInternalHomMap M W) = dualTensorPresheafMap M W :=
    E.apply_symm_apply _
  exact (PresheafOfModules.sheafificationAdjunction_homEquiv_apply _ _).trans h

private theorem dualTensorInternalHomMap_unit :
    (S).unit.app (schemeModuleTensorPresheaf (D[M]) W) ≫
      (schemeModuleDualTensorInternalHomMap M W).val = dualTensorPresheafMap M W :=
  ((S).homEquiv_unit _ _ (schemeModuleDualTensorInternalHomMap M W)).symm.trans
    (dualTensorInternalHomMap_homEquiv M W)

private theorem dualTensorPresheafMap_tmul_eval (U : X.Opens)
    (φ : Γ(D[M], U)) (w : Γ(W, U)) (x : Γ(M, U)) :
    schemeModuleInternalHomSectionEval M W U
      ((dualTensorPresheafMap M W).app (op U) (φ ⊗ₜ[Γ(X, U)] w)) x =
      (show Γ(X, U) from schemeModuleInternalHomSectionEval M (O) U φ x) • w := by
  change schemeModuleInternalHomSectionEval M W U (TensorProduct.lift (dualTensorPair M W (op U))
    (φ ⊗ₜ[Γ(X, U)] w)) x = _
  rw [TensorProduct.lift.tmul]
  let r := dualFamilyEval M φ (𝟙 (op U)) x
  change r • (show W.val.obj (op U) from W.val.map (𝟙 (op U)) w) = r • w
  rw [W.val.map_id]
  rfl

/-- The comparison evaluates a pure tensor by multiplying the section of
the coefficient module by the scalar obtained from the dual section. -/
theorem schemeModuleDualTensorInternalHomMap_app_tensorSection (U : X.Opens)
    (φ : Γ(D[M], U)) (w : Γ(W, U)) (x : Γ(M, U)) :
    schemeModuleInternalHomSectionEval M W U
      ((schemeModuleDualTensorInternalHomMap M W).app U (schemeModuleTensorSection (D[M]) W U φ w)) x =
      (show Γ(X, U) from schemeModuleInternalHomSectionEval M (O) U φ x) • w := by
  change schemeModuleInternalHomSectionEval M W U
      (((S).unit.app _ ≫ (schemeModuleDualTensorInternalHomMap M W).val).app (op U)
        (φ ⊗ₜ[Γ(X, U)] w)) x = _
  rw [dualTensorInternalHomMap_unit]
  exact dualTensorPresheafMap_tmul_eval M W U φ w x

/-- Precomposition commutes with the comparison into internal Hom. -/
theorem schemeModuleDualTensorInternalHomMap_precomp {P : X.Modules} (f : P ⟶ M) :
    schemeModuleTensorLeftMap (schemeModuleInternalHomPrecomp (N := O) f) W ≫
      schemeModuleDualTensorInternalHomMap P W =
    schemeModuleDualTensorInternalHomMap M W ≫ schemeModuleInternalHomPrecomp (N := W) f := by
  let a := schemeModuleTensorLeftPresheafMap (schemeModuleInternalHomPrecomp (N := O) f) W
  have h : a ≫ dualTensorPresheafMap P W =
      dualTensorPresheafMap M W ≫ (schemeModuleInternalHomPrecomp (N := W) f).val := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro φ w
    change TensorProduct.lift (dualTensorPair P W U) (a.app U (φ ⊗ₜ[X.presheaf.obj U] w)) =
      (schemeModuleInternalHomPrecomp (N := W) f).val.app U
        (TensorProduct.lift (dualTensorPair M W U) (φ ⊗ₜ[X.presheaf.obj U] w))
    rw [schemeModuleTensorLeftPresheafMap_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    apply InternalHom.naturalFamilies_ext
    intro V j x
    rfl
  let A := schemeModuleTensorPresheaf (D[M]) W
  let B := schemeModuleTensorPresheaf (D[P]) W
  let C := schemeModuleInternalHom M W
  let D := schemeModuleInternalHom P W
  let E := (S).homEquiv A D
  let k := schemeModuleTensorLeftMap (schemeModuleInternalHomPrecomp (N := O) f) W
  let p := schemeModuleDualTensorInternalHomMap P W
  let m := schemeModuleDualTensorInternalHomMap M W
  let g : C ⟶ D := schemeModuleInternalHomPrecomp (N := W) f
  have hL : E (k ≫ p) = a ≫ (S).homEquiv B D p :=
    (S).homEquiv_naturality_left a p
  have hR : E (m ≫ g) = (S).homEquiv A C m ≫ g.val :=
    (S).homEquiv_naturality_right m g
  apply E.injective
  calc
    E (k ≫ p) = a ≫ (S).homEquiv B D p := hL
    _ = a ≫ dualTensorPresheafMap P W := congrArg (a ≫ ·) (dualTensorInternalHomMap_homEquiv P W)
    _ = dualTensorPresheafMap M W ≫ g.val := h
    _ = (S).homEquiv A C m ≫ g.val := (congrArg (· ≫ g.val) (dualTensorInternalHomMap_homEquiv M W)).symm
    _ = E (m ≫ g) := hR.symm

private theorem dualTensorPresheafMap_bijective [M.IsQuasicoherent] (U : X.Opens)
    (hU : IsAffineOpen U) [Module.Finite Γ(X, U) Γ(M, U)]
    [Module.Projective Γ(X, U) Γ(M, U)] :
    Function.Bijective ((dualTensorPresheafMap M W).app (op U)) := by
  let R := Γ(X, U)
  let d : Γ(D[M], U) ≃ₗ[R] Module.Dual R Γ(M, U) :=
    schemeModuleInternalHomAffineOpenEquiv M (O) U hU
  let e := schemeModuleInternalHomAffineOpenEquiv M W U hU
  let α := TensorProduct.congr d (LinearEquiv.refl R Γ(W, U)) ≪≫ₗ
    dualTensorHomEquiv R Γ(M, U) Γ(W, U) ≪≫ₗ e.symm
  have h : ((dualTensorPresheafMap M W).app (op U)).hom = α.toLinearMap := by
    change (_ : Γ(D[M], U) ⊗[R] Γ(W, U) →ₗ[R] Γ(schemeModuleInternalHom M W, U)) =
      α.toLinearMap
    apply TensorProduct.ext'
    intro φ w
    apply e.injective
    apply LinearMap.ext
    intro x
    change schemeModuleInternalHomSectionEval M W U
        ((dualTensorPresheafMap M W).app (op U) (φ ⊗ₜ[R] w)) x =
      e (e.symm (dualTensorHomEquiv R Γ(M, U) Γ(W, U) (d φ ⊗ₜ[R] w))) x
    rw [LinearEquiv.apply_symm_apply, dualTensorHomEquiv_tmul]
    exact dualTensorPresheafMap_tmul_eval M W U φ w x
  exact (congrArg (fun f : _ →ₗ[R] _ ↦ Function.Bijective f) h).mpr α.bijective

/-- On an affine basis where the source has finite projective sections,
the comparison is an isomorphism of the actual module sheaves. -/
def schemeModuleDualTensorInternalHomIsoOfBasis [M.IsQuasicoherent] {ι : Type v}
    (B : ι → X.Opens) (hB : Opens.IsBasis (Set.range B)) (hAff : ∀ i, IsAffineOpen (B i))
    (hProj : ∀ i, Module.Finite Γ(X, B i) Γ(M, B i) ∧
      Module.Projective Γ(X, B i) Γ(M, B i)) :
    schemeModuleTensor (D[M]) W ≅ schemeModuleInternalHom M W :=
  sheafificationIsoOfBasis B hB _ _ (dualTensorPresheafMap M W) (fun i ↦ by
    let _ := (hProj i).1
    let _ := (hProj i).2
    exact dualTensorPresheafMap_bijective M W (B i) (hAff i))

/-- The comparison for a quasicoherent source with finite projective sections
on every affine open. -/
def schemeModuleDualTensorInternalHomIso [M.IsQuasicoherent]
    (hProj : ∀ U : X.affineOpens, Module.Finite Γ(X, U.1) Γ(M, U.1) ∧
      Module.Projective Γ(X, U.1) Γ(M, U.1)) :
    schemeModuleTensor (D[M]) W ≅ schemeModuleInternalHom M W :=
  schemeModuleDualTensorInternalHomIsoOfBasis M W (fun U : X.affineOpens ↦ U.1)
    (by simpa only [Subtype.range_coe] using X.isBasis_affineOpens) Subtype.property hProj

@[simp] theorem schemeModuleDualTensorInternalHomIso_hom [M.IsQuasicoherent]
    (hProj : ∀ U : X.affineOpens, Module.Finite Γ(X, U.1) Γ(M, U.1) ∧
      Module.Projective Γ(X, U.1) Γ(M, U.1)) :
    (schemeModuleDualTensorInternalHomIso M W hProj).hom = schemeModuleDualTensorInternalHomMap M W :=
  rfl

end QtSelection.Geometry.Canonical
