import QtSelection.Geometry.Canonical.CochainLinearDualExtNaturality
import QtSelection.Geometry.Canonical.SchemeModuleStalkExt

/-!
# Naturality of the native scheme-module stalk Ext comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CochainComplex
open CochainComplex.HomComplex HomologicalComplex

namespace QtSelection.Geometry.Canonical

universe w v u

variable {X : Scheme.{u}}

/-- Each native internal Hom stalk is the module dual after a target line frame is chosen. -/
def schemeModuleReflectedStalkPairing (x : X) (K : CochainComplex X.Modules ℤ) (N : X.Modules)
    (v : schemeModuleStalk N x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x)
    (hEval : ∀ i : ℤ, Function.Bijective (schemeModuleInternalHomStalkEval (K.X i) N x)) (i : ℤ) :
    schemeModuleStalk ((schemeModuleReflectedInternalHom K N).X i) x ≃ₗ[X.presheaf.stalk x]
      Module.Dual (X.presheaf.stalk x) (schemeModuleStalk (K.X (-i)) x) :=
  (LinearEquiv.ofBijective (schemeModuleInternalHomStalkEval (K.X (-i)) N x) (hEval (-i))).trans
    (LinearEquiv.congrRight v)

/-- The degreewise native dual pairing sends the reflected differential to its transpose. -/
theorem schemeModuleReflectedStalkPairing_d (x : X) (K : CochainComplex X.Modules ℤ) (N : X.Modules)
    (v : schemeModuleStalk N x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x)
    (hEval : ∀ i : ℤ, Function.Bijective (schemeModuleInternalHomStalkEval (K.X i) N x)) (i : ℤ)
    (w : schemeModuleStalk ((schemeModuleReflectedInternalHom K N).X i) x) :
    schemeModuleReflectedStalkPairing x K N v hEval (i + 1)
        (schemeModuleStalkMap x ((schemeModuleReflectedInternalHom K N).d i (i + 1)) w) =
      (schemeModuleStalkMap x (K.d (-(i + 1)) (-i))).hom.dualMap
        (schemeModuleReflectedStalkPairing x K N v hEval i w) := by
  apply LinearMap.ext
  intro m
  change v (schemeModuleInternalHomStalkEval (K.X (-(i + 1))) N x
      (schemeModuleStalkMap x ((schemeModuleReflectedInternalHom K N).d i (i + 1)) w) m) =
    v (schemeModuleInternalHomStalkEval (K.X (-i)) N x w
      (schemeModuleStalkMap x (K.d (-(i + 1)) (-i)) m))
  rw [schemeModuleReflectedInternalHom_d]
  exact congrArg v (LinearMap.congr_fun
    (schemeModuleInternalHomStalkEval_precomp (N := N) (K.d (-(i + 1)) (-i)) x w) m)

end QtSelection.Geometry.Canonical
