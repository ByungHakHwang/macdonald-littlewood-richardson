import QtSelection.Geometry.Canonical.SchemeModuleDualHomRestriction

/-!
# Evaluating internal Hom after restriction and change of target
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite PresheafOfModules

namespace QtSelection.Geometry.Canonical

universe u


variable {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M N : X.Modules)

/-- Evaluating a restriction of an internal Hom section uses the same
map between the original section modules on the image open. -/
theorem schemeModuleInternalHomRestrictIso_hom_sectionEval (U : Y.Opens)
    (φ : Γ(schemeModuleInternalHom M N, j ''ᵁ U)) (x : Γ(M, j ''ᵁ U)) :
    schemeModuleInternalHomSectionEval (M.restrict j) (N.restrict j) U
        ((schemeModuleInternalHomRestrictIso j M N).hom.app U φ) x =
      schemeModuleInternalHomSectionEval M N (j ''ᵁ U) φ x := by
  change φ.1 (j.opensFunctor.op.map (𝟙 (op U))) x = φ.1 (𝟙 (op (j ''ᵁ U))) x
  exact InternalHom.congr_app φ (Subsingleton.elim _ _) x

variable (P : X.Modules) {Q Q' : X.Modules}

/-- Internal Hom is covariant in its target, with postcomposition on the
local maps represented by a section. -/
def schemeModuleChartInternalHomPostcomp (f : Q ⟶ Q') :
    schemeModuleInternalHom P Q ⟶ schemeModuleInternalHom P Q' :=
  (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimage
    ((PresheafOfModules.ihomFunctor (R := X.presheaf) P.val).map f.val)

/-- Evaluating a postcomposition applies the target map after the
original section map. -/
theorem schemeModuleChartInternalHomPostcomp_sectionEval (f : Q ⟶ Q') (U : X.Opens)
    (φ : Γ(schemeModuleInternalHom P Q, U)) (x : Γ(P, U)) :
    schemeModuleInternalHomSectionEval P Q' U (schemeModuleChartInternalHomPostcomp P f |>.app U φ) x =
      f.app U (schemeModuleInternalHomSectionEval P Q U φ x) := rfl

end QtSelection.Geometry.Canonical
