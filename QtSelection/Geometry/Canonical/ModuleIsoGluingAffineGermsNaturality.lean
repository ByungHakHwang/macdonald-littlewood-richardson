import QtSelection.Geometry.Canonical.ModuleIsoGluingAffineGerms

/-!
# Naturality of a glued affine section isomorphism
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open QtSelection.Geometry.Cohomology

namespace QtSelection.Geometry.Canonical

universe u v

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
  {ι : Type v} (U : ι → X.Opens) (hAff : ∀ i, IsAffineOpen (U i)) (hCover : (⨆ i, U i) = ⊤)
  (e : ∀ i, ModuleCat.of Γ(X, U i) Γ(M, U i) ≅ ModuleCat.of Γ(X, U i) Γ(N, U i))
  (t : ∀ x : X, schemeModuleStalk M x →ₗ[X.presheaf.stalk x] schemeModuleStalk N x)
  (ht : ∀ i (x : X) (hx : x ∈ U i) (m : Γ(M, U i)),
    t x (schemeModuleStalkGerm M x (U i) hx m) = schemeModuleStalkGerm N x (U i) hx ((e i).hom m))

/-- The globally glued isomorphism has the displayed section map on each
affine open of the given cover. -/
theorem moduleIsoGluingOfAffineGerms_hom_app (i : ι) (m : Γ(M, U i)) :
    (moduleIsoGluingOfAffineGerms U hAff hCover e t ht).hom.app (U i) m = (e i).hom m := by
  let φ (i : ι) := schemeModuleAffineOpenSectionsIso (hAff i) M N (e i)
  have hφ := schemeModuleAffineOpenSectionsIso_hom_onOpen (hAff i) M N (e i)
  unfold moduleIsoGluingOfAffineGerms moduleIsoGluingOfStalks moduleIsoGluing
  change (moduleMorphismGluing U hCover (fun j ↦ (φ j).hom) _).val.app (op (U i)) m = (e i).hom m
  rw [moduleMorphismGluing_apply U hCover (fun j ↦ (φ j).hom) _ i le_rfl m]
  exact congrArg (fun v : ModuleCat.of Γ(X, U i) Γ(M, U i) ⟶ ModuleCat.of Γ(X, U i) Γ(N, U i) ↦ v m) hφ

/-- The affine cover checks naturality of the globally glued comparison. -/
theorem moduleIsoGluingOfAffineGerms_naturality (a : M ⟶ M) (b : N ⟶ N)
    (h : ∀ i (m : Γ(M, U i)), (e i).hom (a.app (U i) m) = b.app (U i) ((e i).hom m)) :
    a ≫ (moduleIsoGluingOfAffineGerms U hAff hCover e t ht).hom =
      (moduleIsoGluingOfAffineGerms U hAff hCover e t ht).hom ≫ b := by
  let g := (moduleIsoGluingOfAffineGerms U hAff hCover e t ht).hom
  have hC (x : X) : ∃ i, x ∈ U i := Opens.mem_iSup.mp (show x ∈ ⨆ i, U i by rw [hCover]; trivial)
  apply schemeModule_hom_ext_of_affineCover_sections _ _ U hAff hC
  intro i
  apply ConcreteCategory.hom_ext
  intro m
  change g.app (U i) (a.app (U i) m) = b.app (U i) (g.app (U i) m)
  exact (moduleIsoGluingOfAffineGerms_hom_app U hAff hCover e t ht i (a.app (U i) m)).trans
    ((h i m).trans (congrArg (b.app (U i)) (moduleIsoGluingOfAffineGerms_hom_app U hAff hCover e t ht i m).symm))

end QtSelection.Geometry.Canonical
