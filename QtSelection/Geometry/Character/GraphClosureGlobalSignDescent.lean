import QtSelection.Geometry.Cohomology.AffineSectionsDetectExact
import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenCohomology

/-!
# Identifying affine-local quotients of a common quasicoherent module
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QtSelection.Geometry.Cohomology QtSelection.Geometry.Canonical

namespace QtSelection.Geometry.Character

universe u v


variable {X : Scheme.{u}} {L P Q : X.Modules}
  [L.IsQuasicoherent] [P.IsQuasicoherent] [Q.IsQuasicoherent]
  {ι : Type v} (U : ι → X.Opens) (hU : ∀ j, IsAffineOpen (U j)) (hCover : ∀ x : X, ∃ j, x ∈ U j)

include hU hCover

private theorem kernel_comp_eq_zero_on_affine_cover
    (f : L ⟶ P) (g : L ⟶ Q) (h : ∀ j (x : Γ(L, U j)), f.app (U j) x = 0 → g.app (U j) x = 0) :
    kernel.ι f ≫ g = 0 := by
  let _ : (kernel f).IsQuasicoherent := isQuasicoherent_kernel f
  apply schemeModule_hom_ext_of_affineCover_sections _ _ U hU hCover
  intro j
  apply ConcreteCategory.hom_ext
  intro x
  have hx := congrArg (fun k : kernel f ⟶ P ↦ k.app (U j) x) (kernel.condition f)
  have hf : f.app (U j) ((kernel.ι f).app (U j) x) = 0 := by
    simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.zero_app, AddCommGrpCat.zero_apply] using hx
  simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.zero_app, AddCommGrpCat.zero_apply] using h j _ hf

/-- Two quasicoherent quotients of the same sheaf identify canonically if
both maps are surjective and have equal kernels on an affine open cover. -/
theorem exists_schemeModuleIso_of_affineCover_equalKernels
    (f : L ⟶ P) (g : L ⟶ Q)
    (hf : ∀ j, Function.Surjective (f.app (U j))) (hg : ∀ j, Function.Surjective (g.app (U j)))
    (h : ∀ j (x : Γ(L, U j)), f.app (U j) x = 0 ↔ g.app (U j) x = 0) :
    ∃ e : P ≅ Q, f ≫ e.hom = g := by
  let _ : Epi f := schemeModule_epi_of_affineCover_sections f U hU hCover hf
  let _ : Epi g := schemeModule_epi_of_affineCover_sections g U hU hCover hg
  let hfg := kernel_comp_eq_zero_on_affine_cover U hU hCover f g (fun j x ↦ (h j x).mp)
  let hgf := kernel_comp_eq_zero_on_affine_cover U hU hCover g f (fun j x ↦ (h j x).mpr)
  let fg := Abelian.epiDesc f g hfg
  let gf := Abelian.epiDesc g f hgf
  have hcomp := Abelian.comp_epiDesc f g hfg
  have hrev := Abelian.comp_epiDesc g f hgf
  refine ⟨{ hom := fg, inv := gf, hom_inv_id := ?_, inv_hom_id := ?_ }, hcomp⟩
  · apply (cancel_epi f).mp
    rw [← Category.assoc, hcomp, hrev, Category.comp_id]
  · apply (cancel_epi g).mp
    rw [← Category.assoc, hrev, hcomp, Category.comp_id]

end QtSelection.Geometry.Character
