import QtSelection.Geometry.Canonical.SchemeModuleSignEigensheaf
import QtSelection.Geometry.Punctual.SignQuotientEigenspace

/-!
# A sign eigensheaf under an affine section comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open QtSelection.Geometry.Canonical

namespace QtSelection.Geometry.Character

universe u v


variable {X : Scheme.{u}} {M : X.Modules} (W : X.Opens)
  {G : Type v} [Finite G] (ρ : G → End M) (χ : G → ℤ)
  {R T : Type u} [CommRing R] [AddCommGroup T] [Module R T]
  (scalar : Γ(X, W) ≃+* R)

local instance : RingHomInvPair scalar.toRingHom scalar.symm.toRingHom := RingHomInvPair.of_ringEquiv scalar
local instance : RingHomInvPair scalar.symm.toRingHom scalar.toRingHom := RingHomInvPair.of_ringEquiv scalar.symm

variable (e : Γ(M, W) ≃ₛₗ[scalar.toRingHom] T) (action : G → T →ₗ[R] T)
  (hAction : ∀ g x, e ((ρ g).asHom.app W x) = action g (e x))

include hAction

omit [Finite G] in
private theorem mem_signSpace_iff_of_semilinear (x : Γ(M, W)) :
    x ∈ schemeModuleSectionSignSpace ρ χ W ↔
      e x ∈ SignIdeal.commonCharacterEigenspace action (fun g ↦ (χ g : R)) := by
  rw [mem_schemeModuleSectionSignSpace, SignIdeal.mem_commonCharacterEigenspace]
  have hs (g : G) : e (χ g • x) = (χ g : R) • e x := by
    rw [map_zsmul, Int.cast_smul_eq_zsmul]
  constructor
  · intro hx g
    rw [← hAction, hx g, hs]
  · intro hx g
    apply e.injective
    rw [hAction, hx g, hs]

/-- An equivariant semilinear comparison of ambient sections identifies the
actual eigensheaf's sections with the corresponding submodule in coordinates. -/
def graphSignSectionsEquivOfSemilinear :
    Γ(schemeModuleSignEigensheaf ρ χ, W) ≃ₛₗ[scalar.toRingHom]
      SignIdeal.commonCharacterEigenspace action (fun g ↦ (χ g : R)) := by
  let s := schemeModuleSignEigensheafSectionsEquiv ρ χ W
  let v := mem_signSpace_iff_of_semilinear W ρ χ scalar e action hAction
  let a : schemeModuleSectionSignSpace ρ χ W ≃ₛₗ[scalar.toRingHom]
      SignIdeal.commonCharacterEigenspace action (fun g ↦ (χ g : R)) :=
    { toFun := fun x ↦ ⟨e x.val, (v x.val).mp x.property⟩
      invFun := fun y ↦ ⟨e.symm y.val, (v _).mpr (by simpa only [e.apply_symm_apply] using y.property)⟩
      left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smulₛₗ e _ _) }
  exact s.trans a

@[simp]
theorem graphSignSectionsEquivOfSemilinear_apply_coe (x : Γ(schemeModuleSignEigensheaf ρ χ, W)) :
    (graphSignSectionsEquivOfSemilinear W ρ χ scalar e action hAction x : T) =
      e ((schemeModuleSignEigensheafι ρ χ).app W x) := by
  change e ((schemeModuleSignEigensheafSectionsEquiv ρ χ W x).val) = _
  rw [schemeModuleSignEigensheafSectionsEquiv_apply_coe]

end QtSelection.Geometry.Character
