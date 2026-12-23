import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Open transport of sections of a structure direct image
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false

variable {X Y : Scheme.{u}} (p : Y ⟶ X)

local notation "P" => (Scheme.Modules.pushforward p).obj (SheafOfModules.unit Y.ringCatSheaf)

/-- Transport in the structure direct image is transport of regular
functions along the equality of inverse image opens. -/
theorem structurePushforward_eqToHom_app {U V : X.Opens} (h : U = V) (x : Γ(P, V)) :
    (P).presheaf.map (eqToHom h).op x =
      Y.presheaf.map (eqToHom (congrArg (fun W ↦ p ⁻¹ᵁ W) h)).op x := by
  subst V
  have h₁ : (eqToHom (rfl : U = U)).op = 𝟙 (op U) := Subsingleton.elim _ _
  have h₂ : (eqToHom (congrArg (fun W ↦ p ⁻¹ᵁ W) (rfl : U = U))).op =
      𝟙 (op (p ⁻¹ᵁ U)) := Subsingleton.elim _ _
  rw [h₁, (P).presheaf.map_id, h₂, Y.presheaf.map_id]
  simp only [ConcreteCategory.id_apply]
  let y : Γ(Y, p ⁻¹ᵁ U) := x
  change y = (𝟙 _ : Γ(Y, p ⁻¹ᵁ U) ⟶ Γ(Y, p ⁻¹ᵁ U)).hom y
  rw [CommRingCat.hom_id, RingHom.id_apply]

end QtSelection.Geometry.Canonical
