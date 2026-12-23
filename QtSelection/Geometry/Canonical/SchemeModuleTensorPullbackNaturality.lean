import QtSelection.Geometry.Canonical.SchemeModuleTensorPullback
import QtSelection.Geometry.Canonical.AffineDualPushforward

/-!
# Naturality of the native tensor pullback comparison
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory

namespace QtSelection.Geometry.Canonical

universe u

local notation "F[" Z "]" => (show (Z).Modules ⥤ PresheafOfModulesOfCommRing (Z).presheaf
  from SheafOfModules.forget (Z).ringCatSheaf)
local notation "S[" Z "]" => PresheafOfModules.sheafificationAdjunction (𝟙 (Z).ringCatSheaf.obj)

variable {X Y : Scheme.{u}} {M N M' N' : X.Modules}

/-- The induced morphism of the actual tensor sheaves. -/
def schemeModuleTensorMap (a : M ⟶ M') (b : N ⟶ N') :
    schemeModuleTensor M N ⟶ schemeModuleTensor M' N' :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (((F[X]).map a) ⊗ₘ ((F[X]).map b))

theorem schemeModuleTensorMap_comp {M'' N'' : X.Modules}
    (a : M ⟶ M') (a' : M' ⟶ M'') (b : N ⟶ N') (b' : N' ⟶ N'') :
    schemeModuleTensorMap (a ≫ a') (b ≫ b') =
      schemeModuleTensorMap a b ≫ schemeModuleTensorMap a' b' := by
  simp only [schemeModuleTensorMap, CategoryTheory.Functor.map_comp, ← tensorHom_comp_tensorHom]

theorem schemeModuleTensorCongrIso_hom (e : M ≅ M') (d : N ≅ N') :
    (schemeModuleTensorCongrIso e d).hom = schemeModuleTensorMap e.hom d.hom := rfl

/-- The induced tensor morphism applies its factors on elementary section tensors. -/
theorem schemeModuleTensorMap_app_tensorSection (a : M ⟶ M') (b : N ⟶ N')
    (U : X.Opens) (m : Γ(M, U)) (n : Γ(N, U)) :
    (schemeModuleTensorMap a b).app U (schemeModuleTensorSection M N U m n) =
      schemeModuleTensorSection M' N' U (a.app U m) (b.app U n) := by
  let P := schemeModuleTensorPresheaf M N
  let h : P ⟶ schemeModuleTensorPresheaf M' N' := (F[X]).map a ⊗ₘ (F[X]).map b
  have e := congrArg (fun l : P ⟶ (F[X]).obj (schemeModuleTensor M' N') ↦
    l.app (op U) (m ⊗ₜ[Γ(X, U)] n)) ((S[X]).unit.naturality h)
  exact e.symm

variable (f : Y ⟶ X)

local notation "L" => Scheme.Modules.pullback f
local notation "A" => Scheme.Modules.pullbackPushforwardAdjunction f

/-- Sections obtained from elementary tensors by the actual pullback unit
detect morphisms from the pullback of a tensor sheaf. -/
theorem schemeModulePullbackTensor_hom_ext (Q : Y.Modules)
    (φ ψ : (L).obj (schemeModuleTensor M N) ⟶ Q)
    (h : ∀ (U : X.Opens) (m : Γ(M, U)) (n : Γ(N, U)),
      φ.app (f ⁻¹ᵁ U) (schemeModulePullbackSectionHom f (schemeModuleTensor M N) U
        (schemeModuleTensorSection M N U m n)) =
      ψ.app (f ⁻¹ᵁ U) (schemeModulePullbackSectionHom f (schemeModuleTensor M N) U
        (schemeModuleTensorSection M N U m n))) : φ = ψ := by
  let P := schemeModuleTensorPresheaf M N
  let T := schemeModuleTensor M N
  let G := (Scheme.Modules.pushforward f).obj Q
  apply ((A).homEquiv T Q).injective
  apply ((S[X]).homEquiv P G).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  exact h U.unop m n

/-- The actual pullback unit is natural on every section. -/
theorem schemeModulePullbackSectionHom_naturality (a : M ⟶ M') (U : X.Opens)
    (m : Γ(M, U)) :
    ((L).map a).app (f ⁻¹ᵁ U) (schemeModulePullbackSectionHom f M U m) =
      schemeModulePullbackSectionHom f M' U (a.app U m) := by
  exact (congrArg (fun l : M ⟶ (Scheme.Modules.pushforward f).obj ((L).obj M') ↦
    l.app U m) ((A).unit.naturality a)).symm

/-- The native tensor pullback comparison is natural in both variables. -/
theorem schemeModuleTensorPullbackMap_naturality (a : M ⟶ M') (b : N ⟶ N') :
    (L).map (schemeModuleTensorMap a b) ≫ schemeModuleTensorPullbackMap f M' N' =
      schemeModuleTensorPullbackMap f M N ≫ schemeModuleTensorMap ((L).map a) ((L).map b) := by
  apply schemeModulePullbackTensor_hom_ext f _
  intro U m n
  simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.ConcreteCategory.comp_apply,
    schemeModulePullbackSectionHom_naturality, schemeModuleTensorMap_app_tensorSection,
    schemeModuleTensorPullbackMap_app_unit_tensorSection]

end QtSelection.Geometry.Canonical
