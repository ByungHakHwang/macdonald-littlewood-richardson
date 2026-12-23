import QtSelection.Geometry.Cohomology.SchemeOrderedCechHorizontalDerived
import QtSelection.Geometry.Cohomology.AffinePushforwardCohomology

/-!
# Base-linear sections of direct images

Section modules of a direct image retain the action of the given affine base when
identified with sections on the inverse image.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open Stacks.CategoryTheory.CechComplex
open QtSelection.Geometry.Cohomology.IncreasingCech

namespace QtSelection.Geometry.Cohomology

universe u

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  (f : X ⟶ Spec (.of R)) (g : Y ⟶ X)

/-- The composite structural coefficient map is obtained by applying the section map
to the original coefficients. -/
theorem schemeConstToPresheaf_preimage (V : X.Opens) (a : R) :
    g.app V (f.constToPresheaf.app (op V) a) =
      (g ≫ f).constToPresheaf.app (op (g ⁻¹ᵁ V)) a := by
  unfold Scheme.Hom.constToPresheaf
  simp only [Scheme.Hom.appLE, Scheme.Hom.comp_app, CommRingCat.comp_apply]
  have h := g.naturality (homOfLE (le_top : V ≤ ⊤)).op
  exact congrArg (fun k : Γ(X, ⊤) ⟶ Γ(Y, g ⁻¹ᵁ V) ↦
    k ((f.app ⊤) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a))) h

/-- The direct image section module and the source section module on the inverse image
are the same sections with the same base action. -/
def schemeModulePushforwardSectionsIso (M : Y.Modules) (V : X.Opens) :
    sectionModuleOverBase f ((Scheme.Modules.pushforward g).obj M) V ≅
      sectionModuleOverBase (g ≫ f) M (g ⁻¹ᵁ V) := by
  let M₀ := sectionModuleOverBase f ((Scheme.Modules.pushforward g).obj M) V
  let M₁ := sectionModuleOverBase (g ≫ f) M (g ⁻¹ᵁ V)
  let e : M₀ ≃ₗ[R] M₁ :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a x ↦ by
        let y : Γ(M, g ⁻¹ᵁ V) := x
        change g.app V (f.constToPresheaf.app (op V) a) • y =
          (g ≫ f).constToPresheaf.app (op (g ⁻¹ᵁ V)) a • y
        rw [schemeConstToPresheaf_preimage] }
  exact e.toModuleIso

@[simp]
theorem schemeModulePushforwardSectionsIso_hom_apply (M : Y.Modules) (V : X.Opens)
    (x : sectionModuleOverBase f ((Scheme.Modules.pushforward g).obj M) V) :
    (schemeModulePushforwardSectionsIso f g M V).hom x = x := rfl

/-- Sections of the direct image agree naturally with sections on the inverse image,
as modules over the original affine base. -/
def schemeLinearSectionsPushforwardIso (V : X.Opens) :
    Scheme.Modules.pushforward g ⋙ schemeLinearSections f V ≅
      schemeLinearSections (g ≫ f) (g ⁻¹ᵁ V) := by
  refine NatIso.ofComponents (fun M ↦ schemeModulePushforwardSectionsIso f g M V) ?_
  intro M N φ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- Global sections of the direct image agree naturally with global sections of the source. -/
def schemeLinearGlobalSectionsPushforwardIso :
    Scheme.Modules.pushforward g ⋙ schemeLinearSections f ⊤ ≅ schemeLinearSections (g ≫ f) ⊤ :=
  schemeLinearSectionsPushforwardIso f g ⊤

@[simp]
theorem schemeLinearGlobalSectionsPushforwardIso_hom_apply (M : Y.Modules)
    (x : (Scheme.Modules.pushforward g ⋙ schemeLinearSections f ⊤).obj M) :
    (schemeLinearGlobalSectionsPushforwardIso f g).hom.app M x = x := rfl

end QtSelection.Geometry.Cohomology
