import QtSelection.Geometry.Canonical.SchemeModuleInternalDualPullbackOfBasis
import QtSelection.Geometry.Canonical.SchemeModuleTensorPullbackNaturality

/-!
# Naturality of native internal dual pullback
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u v

local notation "O[" Z "]" => SheafOfModules.unit (Z).ringCatSheaf

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

local notation "L" => Scheme.Modules.pullback f
local notation "A" => Scheme.Modules.pullbackPushforwardAdjunction f
/-- Sections in the image of the pullback unit on a basis determine a
morphism from an actual inverse image. -/
theorem schemeModulePullback_hom_ext_of_basis {M : X.Modules} {Q : Y.Modules}
    {ι : Type v} (B : ι → X.Opens) (hB : Opens.IsBasis (Set.range B))
    (φ ψ : (L).obj M ⟶ Q)
    (h : ∀ i (m : Γ(M, B i)),
      φ.app (f ⁻¹ᵁ B i) (schemeModulePullbackSectionHom f M (B i) m) =
        ψ.app (f ⁻¹ᵁ B i) (schemeModulePullbackSectionHom f M (B i) m)) : φ = ψ := by
  let G := (Scheme.Modules.pushforward f).obj Q
  apply ((A).homEquiv M Q).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  let F := SheafOfModules.toSheaf X.ringCatSheaf
  apply F.map_injective
  apply ObjectProperty.hom_ext
  apply TopCat.Sheaf.hom_ext (F.obj M).obj (F.obj G) hB
  intro i
  apply ConcreteCategory.hom_ext
  intro m
  exact h i m

set_option hygiene false
local notation "D[" P "]" => schemeModuleInternalHom (P) (O[X])
set_option hygiene true

variable {M N : X.Modules}
  [((Scheme.Modules.pullback f).obj M).IsQuasicoherent]
  [IsIso (schemeModuleTensorPullbackMap f
    (schemeModuleInternalHom M (SheafOfModules.unit X.ringCatSheaf)) M)]
  [IsIso (schemeModuleTensorPullbackMap f
    (schemeModuleInternalHom N (SheafOfModules.unit X.ringCatSheaf)) N)]

/-- The native dual comparison commutes with precomposition by an
arbitrary morphism whenever affine section pullback is scalar extension. -/
theorem schemeModuleInternalDualPullbackMap_naturality_of_basis (a : M ⟶ N)
    {ι : Type v} (B : ι → X.Opens) (hBX : Opens.IsBasis (Set.range B))
    (hV : ∀ i, IsAffineOpen (f ⁻¹ᵁ B i))
    (hM : ∀ i, schemeModulePullbackSectionIsBaseChange f M (B i)) :
    (L).map (schemeModuleInternalHomPrecomp (N := O[X]) a) ≫
        schemeModuleInternalDualPullbackMap f M =
      schemeModuleInternalDualPullbackMap f N ≫
        schemeModuleInternalHomPrecomp (N := O[Y]) ((L).map a) := by
  apply schemeModulePullback_hom_ext_of_basis f B hBX
  intro i φ
  let U := B i
  let V := f ⁻¹ᵁ U
  let A₀ := Γ(X, U)
  let A₁ := Γ(Y, V)
  let M₀ : Type u := Γ(M, U)
  let M₁ : Type u := Γ((L).obj M, V)
  let g := f.app U
  let _ : Algebra A₀ A₁ := g.hom.toAlgebra
  let _ : Module A₀ M₁ := Module.compHom M₁ g.hom
  let _ : IsScalarTower A₀ A₁ M₁ := IsScalarTower.of_compHom A₀ A₁ M₁
  let u : M₀ →ₗ[A₀] M₁ := (schemeModulePullbackSectionHom f M U).hom
  let b : IsBaseChange A₁ u := hM i
  let e := schemeModuleInternalHomAffineOpenEquiv ((L).obj M) (O[Y]) V (hV i)
  let α := schemeModuleInternalHomPrecomp (N := O[X]) a
  let β := schemeModuleInternalHomPrecomp (N := O[Y]) ((L).map a)
  let d := schemeModuleInternalDualPullbackMap f M
  let d' := schemeModuleInternalDualPullbackMap f N
  let z := schemeModulePullbackSectionHom f (D[N]) U φ
  apply e.injective
  apply b.algHom_ext
  intro m
  change schemeModuleInternalHomSectionEval ((L).obj M) (O[Y]) V
      (d.app V (((L).map α).app V z)) (u m) =
    schemeModuleInternalHomSectionEval ((L).obj M) (O[Y]) V
      (β.app V (d'.app V z)) (u m)
  have ha : ((L).map α).app V z = schemeModulePullbackSectionHom f (D[M]) U (α.app U φ) :=
    schemeModulePullbackSectionHom_naturality f α U φ
  have hm : ((L).map a).app V (u m) =
      schemeModulePullbackSectionHom f N U (a.app U m) :=
    schemeModulePullbackSectionHom_naturality f a U m
  have hd :
      schemeModuleInternalHomSectionEval ((L).obj M) (O[Y]) V
        (d.app V (schemeModulePullbackSectionHom f (D[M]) U (α.app U φ))) (u m) =
      g (schemeModuleInternalHomSectionEval M (O[X]) U (α.app U φ) m) :=
    schemeModuleInternalDualPullbackMap_eval_unit f M U (α.app U φ) m
  rw [ha, hd]
  change g (schemeModuleInternalHomSectionEval N (O[X]) U φ (a.app U m)) =
    schemeModuleInternalHomSectionEval ((L).obj N) (O[Y]) V
      (d'.app V z) (((L).map a).app V (u m))
  rw [hm]
  exact (schemeModuleInternalDualPullbackMap_eval_unit f N U φ (a.app U m)).symm

end QtSelection.Geometry.Canonical
