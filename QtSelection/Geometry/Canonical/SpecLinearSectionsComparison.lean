import QtSelection.Geometry.Cohomology.SchemeLinearCechDerived
import QtSelection.Geometry.Canonical.SchemeModuleDualHom

/-!
# Base-linear sections and internal Hom on an affine spectrum

The two global section functors restrict scalars along the same structure map.
The isomorphism with the affine coefficient ring also identifies linear maps
over the structure sections with linear maps over the coefficient ring.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.Modules

universe u

variable (R : CommRingCat.{u})

local notation "PS" => Spec R

namespace QtSelection.Geometry.Cohomology

set_option backward.isDefEq.respectTransparency false in
/-- Sections along the identity of an affine spectrum are its module-valued global sections. -/
def specLinearGlobalSectionsIso :
    schemeLinearSections (R := R) (𝟙 PS) ⊤ ≅ moduleSpecΓFunctor (R := R) := by
  let F := schemeLinearSections (R := R) (𝟙 PS) ⊤
  let G := moduleSpecΓFunctor (R := R)
  let j : Scheme.Hom PS PS := 𝟙 PS
  have ht : j.constToPresheaf.app (op ⊤) =
      (Scheme.ΓSpecIso R).inv ≫ (PS).presheaf.map (⊤ : (PS).Opens).leTop.op := by
    change _ ≫ j.appLE ⊤ ⊤ le_top = _
    simp only [j, Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp]
    rfl
  let e (M : (PS).Modules) : F.obj M ≃ₗ[R] G.obj M :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ by
        let y : Γ(M, ⊤) := x
        change (j.constToPresheaf.app (op ⊤) r) • y = r • y
        exact (congrArg (fun a : CommRingCat.of R ⟶ Γ(PS, ⊤) ↦ a.hom r • y) ht).trans
          (smul_Spec_def (M := M) (U := ⊤) r y).symm }
  refine NatIso.ofComponents (fun M ↦ (e M).toModuleIso) ?_
  intro M N g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

@[simp]
theorem specLinearGlobalSectionsIso_hom_apply (M : (PS).Modules)
    (x : (schemeLinearSections (R := R) (𝟙 PS) ⊤).obj M) :
    (specLinearGlobalSectionsIso R).hom.app M x = x := rfl

end QtSelection.Geometry.Cohomology

namespace QtSelection.Geometry.Canonical

set_option backward.isDefEq.respectTransparency false in
/-- On an affine spectrum, evaluation computes internal Hom sections as linear maps
over its affine coefficient ring. -/
def specModuleInternalHomSectionOverBaseEquiv (M N : (PS).Modules) [M.IsQuasicoherent] :
    Γ(schemeModuleInternalHom M N, ⊤) ≃ₗ[R] (Γ(M, ⊤) →ₗ[R] Γ(N, ⊤)) := by
  have hs : Function.Surjective (algebraMap R Γ(PS, ⊤)) :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).2
  exact ((specModuleInternalHomSectionEquiv M N).restrictScalars R).trans
    (LinearMap.extendScalarsOfSurjectiveEquiv (R := R) (S := Γ(PS, ⊤))
      (M := Γ(M, ⊤)) (N := Γ(N, ⊤)) hs).symm

@[simp]
theorem specModuleInternalHomSectionOverBaseEquiv_apply (M N : (PS).Modules) [M.IsQuasicoherent]
    (φ : Γ(schemeModuleInternalHom M N, ⊤)) (x : Γ(M, ⊤)) :
    specModuleInternalHomSectionOverBaseEquiv R M N φ x =
      schemeModuleInternalHomSectionEval M N ⊤ φ x := rfl

end QtSelection.Geometry.Canonical
