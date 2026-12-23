import QtSelection.Geometry.Canonical.OpenRestrictionSheafificationEvaluation
import QtSelection.Geometry.Canonical.TensorPairing

/-!
# Restriction of the tensor product of scheme modules
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option hygiene false
local notation "P" => schemeModuleTensorPresheaf (M.restrict j) (N.restrict j)
local notation "Q" => (schemePresheafRestrict j).obj (schemeModuleTensorPresheaf M N)
set_option hygiene true

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] (M N : Y.Modules)

private abbrev openTensorRingEquiv (U : X.Opens) :
    Γ(X, U) ≃+* Γ(Y, j ''ᵁ U) :=
  (j.appIso U).symm.commRingCatIsoToRingEquiv

local instance (U : X.Opens) : RingHomInvPair (openTensorRingEquiv j U).toRingHom
    (openTensorRingEquiv j U).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (openTensorRingEquiv j U)

local instance (U : X.Opens) : RingHomInvPair (openTensorRingEquiv j U).symm.toRingHom
    (openTensorRingEquiv j U).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (openTensorRingEquiv j U)

private def openTensorSecondBase (U : X.Opens) (F : Y.Modules) :
    Γ(F.restrict j, U) ≃ₛₗ[(openTensorRingEquiv j U).toRingHom] Γ(F, j ''ᵁ U) :=
  { toAddEquiv := AddEquiv.refl _
    map_smul' := fun _ _ ↦ rfl }

private def openTensorComponent (U : X.Opens) : (P).obj (op U) ≃ₗ[Γ(X, U)] (Q).obj (op U) :=
  let t : (Γ(M.restrict j, U) ⊗[Γ(X, U)] Γ(N.restrict j, U)) ≃ₛₗ[(openTensorRingEquiv j U).toRingHom]
      (Γ(M, j ''ᵁ U) ⊗[Γ(Y, j ''ᵁ U)] Γ(N, j ''ᵁ U)) :=
    TensorProduct.congr (openTensorSecondBase j U M) (openTensorSecondBase j U N)
  { toAddEquiv := t.toAddEquiv
    map_smul' := fun r z ↦ t.map_smul' r z }

private theorem openTensorComponent_tmul (U : X.Opens)
    (m : Γ(M.restrict j, U)) (n : Γ(N.restrict j, U)) :
    openTensorComponent j M N U (m ⊗ₜ[Γ(X, U)] n) =
      (show (Q).obj (op U) from
        (show Γ(M, j ''ᵁ U) from m) ⊗ₜ[Γ(Y, j ''ᵁ U)] (show Γ(N, j ''ᵁ U) from n)) := by
  exact TensorProduct.congr_tmul (openTensorSecondBase j U M) (openTensorSecondBase j U N) m n

private def openTensorPresheafIso : P ≅ Q :=
  PresheafOfModules.isoMk (fun U ↦ (openTensorComponent j M N U.unop).toModuleIso)
    (fun U V f ↦ by
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro m n
      let m' : Γ(M.restrict j, V.unop) := (M.restrict j).val.map f m
      let n' : Γ(N.restrict j, V.unop) := (N.restrict j).val.map f n
      change openTensorComponent j M N V.unop ((P).map f (m ⊗ₜ[Γ(X, U.unop)] n)) =
        (Q).map f (openTensorComponent j M N U.unop (m ⊗ₜ[Γ(X, U.unop)] n))
      rw [show (P).map f (m ⊗ₜ[Γ(X, U.unop)] n) = m' ⊗ₜ[Γ(X, V.unop)] n' from rfl,
        openTensorComponent_tmul, openTensorComponent_tmul]
      rfl)

/-- Restricting the tensor product to an open immersion agrees with
tensoring the restricted scheme modules. -/
def schemeModuleTensorRestrictIso :
    (schemeModuleTensor M N).restrict j ≅ schemeModuleTensor (M.restrict j) (N.restrict j) :=
  (schemePresheafRestrictSheafificationIso j (schemeModuleTensorPresheaf M N)).symm ≪≫
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso (openTensorPresheafIso j M N).symm

/-- The tensor restriction comparison preserves pure tensors under the
actual section identifications of an open immersion. -/
theorem schemeModuleTensorRestrictIso_inv_toSheafify_tmul (U : X.Opens)
    (m : Γ(M.restrict j, U)) (n : Γ(N.restrict j, U)) :
    (schemeModuleTensorRestrictIso j M N).inv.val.app (op U)
      ((CategoryTheory.toSheafify (Opens.grothendieckTopology X) (P).presheaf).app (op U)
        (m ⊗ₜ[Γ(X, U)] n)) =
    (CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
      (schemeModuleTensorPresheaf M N).presheaf).app (op (j ''ᵁ U))
      ((show Γ(M, j ''ᵁ U) from m) ⊗ₜ[Γ(Y, j ''ᵁ U)] (show Γ(N, j ''ᵁ U) from n)) := by
  let t := (openTensorPresheafIso j M N).hom
  let z : (P).obj (op U) := m ⊗ₜ[Γ(X, U)] n
  have h := schemePresheafRestrictSheafificationIso_map_toSheafify j t
  have h₁ := congr($(h).app (op U) z)
  have h₂ : t.app (op U) z =
      (show (Q).obj (op U) from
        (show Γ(M, j ''ᵁ U) from m) ⊗ₜ[Γ(Y, j ''ᵁ U)] (show Γ(N, j ''ᵁ U) from n)) :=
    openTensorComponent_tmul j M N U m n
  apply h₁.trans
  exact congrArg ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
    (schemeModuleTensorPresheaf M N).presheaf).app (op (j ''ᵁ U))) h₂

end QtSelection.Geometry.Canonical
