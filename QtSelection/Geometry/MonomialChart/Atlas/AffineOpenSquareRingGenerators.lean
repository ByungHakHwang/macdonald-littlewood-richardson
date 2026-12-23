import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Ring generators under a map of affine charts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option quotPrecheck false

set_option hygiene false
local notation "U" => i ''ᵁ (⊤ : (Spec R).Opens)
local notation "V" => j ''ᵁ (⊤ : (Spec A).Opens)
set_option hygiene true

variable {X Y : Scheme.{u}} {R A : CommRingCat.{u}}
  (i : Spec R ⟶ X) (j : Spec A ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
  (f : Y ⟶ X) (φ : R ⟶ A) (h : j ≫ f = Spec.map φ ≫ i)

private theorem affineOpenSquareAppLE_congrMap {Y₀ Y₁ : Scheme.{u}} {a b : Y₀ ⟶ Y₁}
    (e : a = b) {U₀ : Y₁.Opens} {V₀ : Y₀.Opens}
    (ha : V₀ ≤ a ⁻¹ᵁ U₀) (hb : V₀ ≤ b ⁻¹ᵁ U₀) :
    a.appLE U₀ V₀ ha = b.appLE U₀ V₀ hb := by
  subst b
  rfl

include h in
/-- Pullback on the rings of two affine chart images uses the prescribed
map of affine coefficients. -/
theorem affineOpenSquareRing_appLE_top (hV : (V) ≤ f ⁻¹ᵁ (U)) :
    f.appLE (U) (V) hV ≫ (j.appIso ⊤).hom = (i.appIso ⊤).hom ≫ (Spec.map φ).appTop := by
  have h₀ : (⊤ : (Spec A).Opens) ≤ (j ≫ f) ⁻¹ᵁ (U) :=
    (j.preimage_image_eq ⊤).ge.trans (j.preimage_mono hV)
  have h₁ : (⊤ : (Spec A).Opens) ≤ (Spec.map φ ≫ i) ⁻¹ᵁ (U) :=
    (show (⊤ : (Spec A).Opens) ≤ (Spec.map φ) ⁻¹ᵁ ⊤ from le_rfl).trans
      ((Spec.map φ).preimage_mono (i.preimage_image_eq ⊤).ge)
  calc
    _ = (j ≫ f).appLE (U) ⊤ h₀ := by
      rw [j.appIso_hom', Scheme.Hom.appLE_comp_appLE]
    _ = (Spec.map φ ≫ i).appLE (U) ⊤ h₁ := affineOpenSquareAppLE_congrMap h h₀ h₁
    _ = _ := by
      rw [i.appIso_hom']
      let a := i.appLE (U) ⊤ (i.preimage_image_eq ⊤).ge
      have e : (Spec.map φ).appLE (⊤ : (Spec R).Opens) (⊤ : (Spec A).Opens) le_rfl =
          (Spec.map φ).appTop := (Spec.map φ).appLE_eq_app
      exact (Scheme.Hom.appLE_comp_appLE (Spec.map φ) i (U) ⊤ ⊤
        (i.preimage_image_eq ⊤).ge le_rfl).symm.trans (congrArg (a ≫ ·) e)

include h in
/-- The preceding equality takes the section represented by a coefficient
generator to the generator represented by its coefficient image. -/
theorem affineOpenSquareRing_appLE_top_generator (hV : (V) ≤ f ⁻¹ᵁ (U)) (r : R) :
    (j.appIso ⊤).hom (f.appLE (U) (V) hV ((i.appIso ⊤).inv ((Scheme.ΓSpecIso R).inv r))) =
      (Scheme.ΓSpecIso A).inv (φ r) := by
  let x := (Scheme.ΓSpecIso R).inv r
  let y := (i.appIso ⊤).inv x
  have hy : (i.appIso ⊤).hom y = x := (i.appIso ⊤).commRingCatIsoToRingEquiv.apply_symm_apply x
  have hxy := congrArg (fun k : Γ(X, U) ⟶ Γ(Spec A, ⊤) ↦ k y)
    (affineOpenSquareRing_appLE_top i j f φ h hV)
  have hz := congrArg (fun k : R ⟶ Γ(Spec A, ⊤) ↦ k r) (Scheme.ΓSpecIso_inv_naturality φ)
  exact hxy.trans ((congrArg (Spec.map φ).appTop hy).trans hz.symm)

end QtSelection.Geometry.MonomialChart.Atlas
