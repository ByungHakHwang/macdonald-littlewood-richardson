import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-!
# Restriction on section rings of nested closed subschemes
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Canonical

universe u

private theorem appLE_congrSchemeHom {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (he : f = g) (U : Y.Opens) (W : X.Opens)
    (hf : W ≤ f ⁻¹ᵁ U) (hg : W ≤ g ⁻¹ᵁ U) : f.appLE U W hf = g.appLE U W hg := by
  subst g
  rfl

/-- Restricting ambient sections to a closed subscheme and then to a
smaller closed subscheme is the direct restriction to the latter. -/
theorem idealSubschemeInclusion_appLE {X Y : Scheme.{u}} (p : X ⟶ Y)
    {I J : X.IdealSheafData} (h : I ≤ J) (U : Y.Opens) (V : X.Opens) (hV : V = p ⁻¹ᵁ U) :
    let W := (I.subschemeι ≫ p) ⁻¹ᵁ U
    let W' := (J.subschemeι ≫ p) ⁻¹ᵁ U
    I.subschemeι.appLE V W (by rw [hV]; rfl) ≫
      (Scheme.IdealSheafData.inclusion h).appLE W W' (by
        change (J.subschemeι ≫ p) ⁻¹ᵁ U ≤
          (Scheme.IdealSheafData.inclusion h) ⁻¹ᵁ ((I.subschemeι ≫ p) ⁻¹ᵁ U)
        rw [← Scheme.IdealSheafData.inclusion_subschemeι_assoc h p]
        rfl) =
    J.subschemeι.appLE V W' (by rw [hV]; rfl) := by
  dsimp only
  rw [Scheme.Hom.appLE_comp_appLE]
  exact appLE_congrSchemeHom (Scheme.IdealSheafData.inclusion_subschemeι h) _ _ _ _

end QtSelection.Geometry.Canonical
