import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Linear coordinates for regular functions on a structure direct image
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

section Rings

variable {R S T A : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing A]
  [Algebra T A] (f : R →+* S) (g : R →+* T) (e : S ≃+* A)
  (he : e.toRingHom.comp f = (algebraMap T A).comp g)

/-- An isomorphism of regular function rings that respects the base map
is linear over the base, with the target viewed as an algebra over the
new coefficient ring. -/
def moduleCatRegularScalarIso :
    (ModuleCat.restrictScalars f).obj (ModuleCat.of S S) ≅
      (ModuleCat.restrictScalars g).obj (ModuleCat.of T A) := by
  let M := (ModuleCat.restrictScalars f).obj (ModuleCat.of S S)
  let N := (ModuleCat.restrictScalars g).obj (ModuleCat.of T A)
  let h : M ≃ₗ[R] N :=
    { __ := e.toAddEquiv
      map_smul' := fun r x ↦ by
        let x₀ : S := x
        change e (f r * x₀) = g r • e x₀
        have hr : e (f r) = algebraMap T A (g r) := DFunLike.congr_fun he r
        rw [map_mul, hr, Algebra.smul_def] }
  exact h.toModuleIso

@[simp]
theorem moduleCatRegularScalarIso_hom_apply (x : S) :
    (moduleCatRegularScalarIso f g e he).hom x = e x := rfl

end Rings

/-- The structure direct-image sections on an open have the regular
module structure induced by the structural ring map. -/
def schemeModuleStructurePushforwardSectionIso {X Y : Scheme.{u}} (p : Y ⟶ X) (V : X.Opens) :
    ((Scheme.Modules.pushforward p).obj (SheafOfModules.unit Y.ringCatSheaf)).val.obj (op V) ≅
      (ModuleCat.restrictScalars (p.app V).hom).obj (ModuleCat.of Γ(Y, p ⁻¹ᵁ V) Γ(Y, p ⁻¹ᵁ V)) :=
  Iso.refl _

@[simp]
theorem schemeModuleStructurePushforwardSectionIso_hom_apply {X Y : Scheme.{u}} (p : Y ⟶ X) (V : X.Opens)
    (x : Γ((Scheme.Modules.pushforward p).obj (SheafOfModules.unit Y.ringCatSheaf), V)) :
    (schemeModuleStructurePushforwardSectionIso p V).hom x = x := rfl

end QtSelection.Geometry.Canonical
