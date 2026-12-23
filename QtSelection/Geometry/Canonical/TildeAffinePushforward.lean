import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Affine pushforward of associated module sheaves
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

variable {R A : CommRingCat.{u}} (f : R ⟶ A)

/-- The pushforward along an affine map of spectra agrees with scalar
restriction on an associated module sheaf. -/
def tildePushforwardAffineIso (M : ModuleCat.{u} A) :
    (Scheme.Modules.pushforward (Spec.map f)).obj (tilde M) ≅
      tilde ((ModuleCat.restrictScalars f.hom).obj M) := by
  let N := (Scheme.Modules.pushforward (Spec.map f)).obj (tilde M)
  let : IsIso N.fromTildeΓ := isIso_fromTildeΓ_pushforward f (tilde M)
  let eval := TopCat.Sheaf.forget (ModuleCat R) (Spec R) ⋙
    (evaluation (Spec R).Opensᵒᵖ (ModuleCat R)).obj (op ⊤)
  let e := eval.mapIso ((pushforwardCompModulesSpecToSheafIso f).app (tilde M))
  let i : (moduleSpecΓFunctor (R := R)).obj N ≅
      (ModuleCat.restrictScalars f.hom).obj ((moduleSpecΓFunctor (R := A)).obj (tilde M)) := e
  exact (asIso N.fromTildeΓ).symm ≪≫ (tilde.functor R).mapIso
    (i ≪≫ (ModuleCat.restrictScalars f.hom).mapIso
      (((tilde.toTildeΓNatIso (R := A)).app M).symm))

end QtSelection.Geometry.Canonical
