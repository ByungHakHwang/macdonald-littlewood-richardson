import QtSelection.Geometry.Canonical.ModuleMorphismGluing

/-!
# Affine overlap checks for gluing morphisms of scheme modules
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u

variable {X : Scheme.{u}} {M N : X.Modules}

/-- The sectionwise action of an open-subscheme morphism commutes with restriction. -/
theorem moduleMorphismOnOpen_naturality (U : X.Opens) (φ : M.restrict U.ι ⟶ N.restrict U.ι)
    {V W : X.Opens} (hVW : V ≤ W) (hW : W ≤ U) (x : M.val.obj (op W)) :
    moduleMorphismOnOpen U φ (hVW.trans hW) (M.val.map (homOfLE hVW).op x) =
      N.val.map (homOfLE hVW).op (moduleMorphismOnOpen U φ hW x) := by
  let i : Over.mk (homOfLE (hVW.trans hW)) ⟶ Over.mk (homOfLE hW) := Over.homMk (homOfLE hVW)
  exact PresheafOfModules.naturality_apply (moduleMorphismOver U φ).val i.op x

end QtSelection.Geometry.Canonical
