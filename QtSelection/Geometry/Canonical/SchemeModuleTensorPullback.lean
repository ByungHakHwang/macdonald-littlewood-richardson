import QtSelection.Algebra.TensorProductLocalizationMap
import QtSelection.Geometry.Canonical.SchemeModulePullbackOfBasis
import QtSelection.Geometry.Canonical.SchemeModuleTensorUnit
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction

/-!
# The canonical pullback morphism for a tensor of scheme modules
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped MonoidalCategory TensorProduct

namespace QtSelection.Geometry.Canonical

open QtSelection.Algebra

universe u v

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

local notation "L" => Scheme.Modules.pullback f
local notation "A" => Scheme.Modules.pullbackPushforwardAdjunction f
local notation "Push" => PresheafOfModules.pushforward f.toRingCatSheafHom.hom

/-- The scalar-linear form of the pullback adjunction unit over one open. -/
abbrev schemeModulePullbackSectionHom (M : X.Modules) (U : X.Opens) :
    M.val.obj (op U) ⟶ (ModuleCat.restrictScalars (f.app U).hom).obj
      (((L).obj M).val.obj (op (f ⁻¹ᵁ U))) :=
  ((A).unit.app M).val.app (op U)

/-- The pullback unit presents the section module over the new coefficient
ring by extension of scalars. -/
def schemeModulePullbackSectionIsBaseChange (M : X.Modules) (U : X.Opens) : Prop := by
  let R : CommRingCat.{u} := Γ(X, U)
  let S : CommRingCat.{u} := Γ(Y, f ⁻¹ᵁ U)
  let g : R ⟶ S := f.app U
  let M₀ : ModuleCat.{u} R := M.val.obj (op U)
  let M₁ : ModuleCat.{u} S := ((L).obj M).val.obj (op (f ⁻¹ᵁ U))
  let h : M₀ ⟶ (ModuleCat.restrictScalars g.hom).obj M₁ := schemeModulePullbackSectionHom f M U
  let _ : Algebra R S := g.hom.toAlgebra
  let _ : Module R M₁ := Module.compHom M₁ g.hom
  let _ : IsScalarTower R S M₁ := IsScalarTower.of_compHom R S M₁
  exact IsBaseChange (M := M₀) (N := M₁) S h.hom

variable (M N : X.Modules)

private def schemeModuleTensorPullbackPresheafApp (U : X.Opens) :
    (schemeModuleTensorPresheaf M N).obj (op U) ⟶
      ((Push).obj (schemeModuleTensorPresheaf ((L).obj M) ((L).obj N))).obj (op U) := by
  let R : CommRingCat.{u} := Γ(X, U)
  let S : CommRingCat.{u} := Γ(Y, f ⁻¹ᵁ U)
  let g : R →+* S := (f.app U).hom
  let M₀ : ModuleCat.{u} R := M.val.obj (op U)
  let N₀ : ModuleCat.{u} R := N.val.obj (op U)
  let M' : ModuleCat.{u} S := ((L).obj M).val.obj (op (f ⁻¹ᵁ U))
  let N' : ModuleCat.{u} S := ((L).obj N).val.obj (op (f ⁻¹ᵁ U))
  let i : M₀ ⟶ (ModuleCat.restrictScalars g).obj M' := schemeModulePullbackSectionHom f M U
  let j : N₀ ⟶ (ModuleCat.restrictScalars g).obj N' := schemeModulePullbackSectionHom f N U
  let θ : (M₀ ⊗ N₀) ⟶ (ModuleCat.restrictScalars g).obj (M' ⊗ N') :=
    (i ⊗ₘ j) ≫ Functor.LaxMonoidal.μ (ModuleCat.restrictScalars g) M' N'
  exact θ

private theorem schemeModuleTensorPullbackPresheafApp_tmul (U : X.Opens)
    (m : Γ(M, U)) (n : Γ(N, U)) :
    schemeModuleTensorPullbackPresheafApp f M N U (m ⊗ₜ[Γ(X, U)] n) =
      schemeModulePullbackSectionHom f M U m ⊗ₜ[Γ(Y, f ⁻¹ᵁ U)]
        schemeModulePullbackSectionHom f N U n := by
  let R : CommRingCat.{u} := Γ(X, U)
  let S : CommRingCat.{u} := Γ(Y, f ⁻¹ᵁ U)
  let g : R →+* S := (f.app U).hom
  let P₀ : ModuleCat.{u} R := M.val.obj (op U)
  let Q₀ : ModuleCat.{u} R := N.val.obj (op U)
  let P₁ : ModuleCat.{u} S := ((L).obj M).val.obj (op (f ⁻¹ᵁ U))
  let Q₁ : ModuleCat.{u} S := ((L).obj N).val.obj (op (f ⁻¹ᵁ U))
  let i : P₀ ⟶ (ModuleCat.restrictScalars g).obj P₁ := schemeModulePullbackSectionHom f M U
  let j : Q₀ ⟶ (ModuleCat.restrictScalars g).obj Q₁ := schemeModulePullbackSectionHom f N U
  let μ := Functor.LaxMonoidal.μ (ModuleCat.restrictScalars g) P₁ Q₁
  change μ ((i ⊗ₘ j) ((show P₀ from m) ⊗ₜ[R] (show Q₀ from n))) = _
  exact (congrArg (fun z ↦ μ z) (ModuleCat.MonoidalCategory.tensorHom_tmul i j m n)).trans
    (ModuleCat.restrictScalars_μ_tmul g P₁ Q₁ (i m) (j n))

/-- The presheaf comparison applies the pullback unit separately to the
two factors of each section tensor. -/
def schemeModuleTensorPullbackPresheafMap :
    schemeModuleTensorPresheaf M N ⟶
      (Push).obj (schemeModuleTensorPresheaf ((L).obj M) ((L).obj N)) where
  app U := schemeModuleTensorPullbackPresheafApp f M N U.unop
  naturality {U V} i := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m n
    change schemeModuleTensorPullbackPresheafApp f M N V.unop
      (M.val.map i m ⊗ₜ[Γ(X, V.unop)] N.val.map i n) =
      ((Push).obj (schemeModuleTensorPresheaf ((L).obj M) ((L).obj N))).map i
        (schemeModuleTensorPullbackPresheafApp f M N U.unop (m ⊗ₜ[Γ(X, U.unop)] n))
    rw [schemeModuleTensorPullbackPresheafApp_tmul, schemeModuleTensorPullbackPresheafApp_tmul]
    let k := (Opens.map f.base).op.map i
    let m' : Γ((L).obj M, f ⁻¹ᵁ V.unop) := ((L).obj M).val.map k
      (schemeModulePullbackSectionHom f M U.unop m)
    let n' : Γ((L).obj N, f ⁻¹ᵁ V.unop) := ((L).obj N).val.map k
      (schemeModulePullbackSectionHom f N U.unop n)
    change _ = m' ⊗ₜ[Γ(Y, f ⁻¹ᵁ V.unop)] n'
    exact congrArg₂ (TensorProduct.tmul (Γ(Y, f ⁻¹ᵁ V.unop)))
      (PresheafOfModules.naturality_apply ((A).unit.app M).val i m)
      (PresheafOfModules.naturality_apply ((A).unit.app N).val i n)

/-- The canonical morphism from the pullback of the tensor sheaf to the
tensor sheaf of the two pullbacks. -/
def schemeModuleTensorPullbackMap :
    (L).obj (schemeModuleTensor M N) ⟶ schemeModuleTensor ((L).obj M) ((L).obj N) :=
  schemeModulePullbackSheafificationComparison f _ _ (schemeModuleTensorPullbackPresheafMap f M N)

/-- The comparison maps the adjunction-unit image of a tensor section to
the tensor of the two adjunction-unit images. -/
theorem schemeModuleTensorPullbackMap_app_unit_tensorSection (U : X.Opens)
    (m : Γ(M, U)) (n : Γ(N, U)) :
    (schemeModuleTensorPullbackMap f M N).app (f ⁻¹ᵁ U)
      (schemeModulePullbackSectionHom f (schemeModuleTensor M N) U
        (schemeModuleTensorSection M N U m n)) =
    schemeModuleTensorSection ((L).obj M) ((L).obj N) (f ⁻¹ᵁ U)
      (schemeModulePullbackSectionHom f M U m) (schemeModulePullbackSectionHom f N U n) := by
  let SX := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let SY := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
  let P₀ := schemeModuleTensorPresheaf M N
  let Q₀ := schemeModuleTensorPresheaf ((L).obj M) ((L).obj N)
  let M₀ := schemeModuleTensor M N
  let N₀ := schemeModuleTensor ((L).obj M) ((L).obj N)
  let η := schemeModuleTensorPullbackPresheafMap f M N
  let v : P₀ ⟶ (Push).obj N₀.val := η ≫ (Push).map (SY.unit.app Q₀)
  let E := PresheafOfModules.sheafificationHomEquiv («P» := P₀)
    (F := (Scheme.Modules.pushforward f).obj N₀) (𝟙 X.ringCatSheaf.obj)
  let q := E.symm v
  let φ := schemeModuleTensorPullbackMap f M N
  have hq : (A).homEquiv M₀ N₀ φ = q :=
    ((A).homEquiv M₀ N₀).apply_symm_apply q
  have hφ : (A).unit.app M₀ ≫ (Scheme.Modules.pushforward f).map φ = q :=
    ((A).homEquiv_unit M₀ N₀ φ).symm.trans hq
  have hv : SX.unit.app P₀ ≫ q.val = v :=
    (SX.homEquiv_unit P₀ ((Scheme.Modules.pushforward f).obj N₀) q).symm.trans (E.apply_symm_apply v)
  let z : P₀.obj (op U) := m ⊗ₜ[Γ(X, U)] n
  calc
    _ = (SX.unit.app P₀ ≫ q.val).app (op U) z := by
      rw [← hφ]
      rfl
    _ = v.app (op U) z := congrArg (fun k : P₀ ⟶ (Push).obj N₀.val ↦ k.app (op U) z) hv
    _ = _ := by
      change (SY.unit.app Q₀).app (op (f ⁻¹ᵁ U)) (schemeModuleTensorPullbackPresheafApp f M N U z) = _
      rw [schemeModuleTensorPullbackPresheafApp_tmul]
      rfl

/-- If the pullback units on the chosen basis are extensions of scalars,
the tensor comparison is an actual isomorphism of sheaves. -/
theorem schemeModuleTensorPullbackMap_isIso_of_basis {ι : Type v}
    (B : ι → X.Opens) (hBX : Opens.IsBasis (Set.range B))
    (hBY : Opens.IsBasis (Set.range (fun i ↦ f ⁻¹ᵁ B i)))
    (hM : ∀ i, schemeModulePullbackSectionIsBaseChange f M (B i))
    (hN : ∀ i, schemeModulePullbackSectionIsBaseChange f N (B i)) :
    IsIso (schemeModuleTensorPullbackMap f M N) := by
  apply schemeModulePullbackSheafificationComparison_isIso f _ _ _ B hBX hBY
  intro i E
  let U := B i
  let R : CommRingCat.{u} := Γ(X, U)
  let S : CommRingCat.{u} := Γ(Y, f ⁻¹ᵁ U)
  let g : R ⟶ S := f.app U
  let P₀ : ModuleCat.{u} R := M.val.obj (op U)
  let Q₀ : ModuleCat.{u} R := N.val.obj (op U)
  let P₁ : ModuleCat.{u} S := ((L).obj M).val.obj (op (f ⁻¹ᵁ U))
  let Q₁ : ModuleCat.{u} S := ((L).obj N).val.obj (op (f ⁻¹ᵁ U))
  let uM : P₀ ⟶ (ModuleCat.restrictScalars g.hom).obj P₁ := schemeModulePullbackSectionHom f M U
  let uN : Q₀ ⟶ (ModuleCat.restrictScalars g.hom).obj Q₁ := schemeModulePullbackSectionHom f N U
  let _ : Algebra R S := g.hom.toAlgebra
  let _ : Module R P₁ := Module.compHom P₁ g.hom
  let _ : Module R Q₁ := Module.compHom Q₁ g.hom
  let _ : IsScalarTower R S P₁ := IsScalarTower.of_compHom R S P₁
  let _ : IsScalarTower R S Q₁ := IsScalarTower.of_compHom R S Q₁
  let η := schemeModuleTensorPullbackPresheafApp f M N U
  let η₀ : P₀ ⊗[R] Q₀ →ₗ[R] P₁ ⊗[S] Q₁ := η.hom
  let iM : P₀ →ₗ[R] P₁ := uM.hom
  let iN : Q₀ →ₗ[R] Q₁ := uN.hom
  have hη : η₀ = tensorProductBaseChangeMap (S := S) iM iN := by
    apply TensorProduct.ext'
    intro m n
    exact (schemeModuleTensorPullbackPresheafApp_tmul f M N U m n).trans
      (tensorProductBaseChangeMap_tmul (S := S) iM iN m n).symm
  apply moduleCat_precomp_restrictScalars_bijective_of_isBaseChange g
    (B := P₀ ⊗ Q₀) (D := P₁ ⊗ Q₁) η E
  change IsBaseChange S η₀
  rw [hη]
  exact isBaseChange_tensorProductBaseChangeMap (S := S) iM iN (hM i) (hN i)

end QtSelection.Geometry.Canonical
