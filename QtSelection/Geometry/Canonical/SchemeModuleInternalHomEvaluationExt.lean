import QtSelection.Geometry.Canonical.SchemeModuleDualHom

/-!
# Determining a morphism into internal Hom by its section evaluations
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite PresheafOfModules

namespace QtSelection.Geometry.Canonical

universe u


variable {X : Scheme.{u}} (P Q : X.Modules)

local notation "H" => schemeModuleInternalHom P Q

/-- Evaluating a restricted internal Hom section gives its component at
the indicated subopen of the original domain. -/
theorem schemeModuleInternalHomSectionEval_restrict {U V : X.Opens} (r : op U ⟶ op V)
    (φ : Γ(H, U)) (x : Γ(P, V)) :
    schemeModuleInternalHomSectionEval P Q V ((H).val.map r φ) x = φ.1 r x := by
  change φ.1 (r ≫ 𝟙 (op V)) x = _
  exact InternalHom.congr_app φ (Category.comp_id r) x

end QtSelection.Geometry.Canonical
