import QtSelection.Geometry.Cohomology.SchemeStructureGlobalSections

/-!
# Restriction of global scalar multiplication
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Cohomology

universe u


/-- Restricting multiplication by a global function along an open
immersion is multiplication by its actual pullback. -/
theorem schemeModuleGlobalScalar_restrict {X Y : Scheme.{u}} (i : Y ⟶ X) [IsOpenImmersion i]
    (M : X.Modules) (a : Γ(X, ⊤)) :
    (Scheme.Modules.restrictFunctor i).map (schemeModuleGlobalScalar M a) =
      schemeModuleGlobalScalar (M.restrict i) (i.appTop a) := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  let V := i ''ᵁ U
  let x' : Γ(M, V) := x
  have hL : X.presheaf.map V.leTop.op ≫ (i.appIso U).hom = i.appLE ⊤ U le_top := by
    rw [i.appIso_hom', i.map_appLE]
  have hR : i.appTop ≫ Y.presheaf.map U.leTop.op = i.appLE ⊤ U le_top := rfl
  have h := congrArg (fun k : Γ(X, ⊤) ⟶ Γ(Y, U) ↦ (i.appIso U).inv (k a)) (hL.trans hR.symm)
  have hInv := congrArg (fun k : Γ(X, V) ⟶ Γ(X, V) ↦ k (X.presheaf.map V.leTop.op a))
    (i.appIso U).hom_inv_id
  have hCoeff : X.presheaf.map V.leTop.op a =
      (i.appIso U).inv (Y.presheaf.map U.leTop.op (i.appTop a)) := hInv.symm.trans h
  have h1 := schemeModuleGlobalScalar_app M a V x'
  have h2 := schemeModuleGlobalScalar_app (M.restrict i) (i.appTop a) U x
  exact h1.trans ((congrArg (fun r : Γ(X, V) ↦ r • x') hCoeff).trans h2.symm)

end QtSelection.Geometry.Cohomology
