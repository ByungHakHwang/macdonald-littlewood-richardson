import QtSelection.Geometry.Canonical.SchemeModuleTwistedDualPullbackAction

/-!
# Transport of precomposition through twisted dual pullback and its coefficient isomorphism
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Canonical

universe u

set_option hygiene false
local notation "L" => Scheme.Modules.pullback f
local notation "O" => SheafOfModules.unit Y.ringCatSheaf
local notation "t" => schemeModuleTwistedDualPullbackPreimmersionIso f M W hproj
local notation "d" => schemeModuleTensorCongrIso ((schemeModuleInternalHomFunctor (O)).mapIso c.symm.op) w
set_option hygiene true

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsAffineHom f] [IsPreimmersion f]
  (M W : X.Modules) [M.IsQuasicoherent] [W.IsQuasicoherent]
  (hproj : ∀ U : X.affineOpens,
    Module.Finite Γ(X, U.1) Γ(M, U.1) ∧ Module.Projective Γ(X, U.1) Γ(M, U.1))

variable {M' W' : Y.Modules} (c : (Scheme.Modules.pullback f).obj M ≅ M')
  (w : (Scheme.Modules.pullback f).obj W ≅ W')

/-- A twisted dual pullback followed by comparison of its two factors
intertwines precomposition when the original-module comparison intertwines
the two endomorphisms. -/
theorem schemeModuleTwistedDualPullbackPreimmersionIso_transport_precomp
    (a : M ⟶ M) (b : M' ⟶ M') (h : (L).map a ≫ c.hom = c.hom ≫ b) :
    (L).map (schemeModuleTwistedDualPrecomp W a) ≫ ((t) ≪≫ (d)).hom =
      ((t) ≪≫ (d)).hom ≫ schemeModuleTwistedDualPrecomp W' b := by
  have h₁ := schemeModuleTwistedDualPullbackPreimmersionIso_precomp W f M hproj a
  have h₂ := schemeModuleTwistedDualCongrIso_precomp ((L).obj W) c w ((L).map a) b h
  change (L).map (schemeModuleTwistedDualPrecomp W a) ≫ ((t).hom ≫ (d).hom) =
    ((t).hom ≫ (d).hom) ≫ schemeModuleTwistedDualPrecomp W' b
  rw [← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc]

end QtSelection.Geometry.Canonical
