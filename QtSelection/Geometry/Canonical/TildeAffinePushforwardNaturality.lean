import QtSelection.Geometry.Canonical.TildeAffinePushforwardEvaluation

/-!
# Naturality of the affine associated-module pushforward
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

/-- Morphisms from an associated sheaf are determined by their values on
module generators in global sections. -/
theorem tildeHom_ext_of_top_generators {R : CommRingCat.{u}}
    {M : ModuleCat.{u} R} {N : (Spec R).Modules} {f g : tilde M ⟶ N}
    (h : ∀ m : M, f.app ⊤ (tilde.toOpen M ⊤ m) = g.app ⊤ (tilde.toOpen M ⊤ m)) : f = g := by
  apply ((tilde.adjunction (R := R)).homEquiv M N).injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  exact h m

/-- An associated-sheaf morphism acts on original module generators by the
original module map. -/
theorem tilde_map_app_toOpen {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (U : (Spec R).Opens) (x : M) :
    (tilde.map f).app U (tilde.toOpen M U x) = tilde.toOpen N U (f x) :=
  congrArg (fun k ↦ k x) (tilde.toOpen_map_app f U)

/-- The inverse associated-module comparison for affine pushforward is
natural in the actual module morphism. -/
@[reassoc]
theorem tildePushforwardAffineIso_inv_natural {R A : CommRingCat.{u}} (f : R ⟶ A)
    {M N : ModuleCat.{u} A} (g : M ⟶ N) :
    (tilde.functor R).map ((ModuleCat.restrictScalars f.hom).map g) ≫
        (tildePushforwardAffineIso f N).inv =
      (tildePushforwardAffineIso f M).inv ≫
        (Scheme.Modules.pushforward (Spec.map f)).map ((tilde.functor A).map g) := by
  apply tildeHom_ext_of_top_generators
  intro m
  let Q := ModuleCat.restrictScalars f.hom
  let W : (Spec R).Opens := ⊤
  let P := Spec.map f ⁻¹ᵁ W
  let h := tilde_map_app_toOpen (Q.map g) W m
  let h' := tilde_map_app_toOpen g P (show M from m)
  exact (congrArg (fun z : Γ(tilde (Q.obj N), W) ↦ (tildePushforwardAffineIso f N).inv.app W z) h).trans
    ((tildePushforwardAffineIso_inv_toOpen f N W ((Q.map g) m)).trans
      (h'.symm.trans (congrArg (fun z : Γ(tilde M, P) ↦ (tilde.map g).app P z)
        (tildePushforwardAffineIso_inv_toOpen f M W m).symm)))

/-- The affine direct image comparison carries morphisms of associated
sheaves to the associated morphisms after scalar restriction. -/
@[reassoc]
theorem tildePushforwardAffineIso_naturality {R A : CommRingCat.{u}} (f : R ⟶ A)
    {M N : ModuleCat.{u} A} (g : M ⟶ N) :
    (Scheme.Modules.pushforward (Spec.map f)).map ((tilde.functor A).map g) ≫
        (tildePushforwardAffineIso f N).hom =
      (tildePushforwardAffineIso f M).hom ≫
        (tilde.functor R).map ((ModuleCat.restrictScalars f.hom).map g) := by
  let t := (tilde.functor R).map ((ModuleCat.restrictScalars f.hom).map g)
  let v := (Scheme.Modules.pushforward (Spec.map f)).map ((tilde.functor A).map g)
  let e := tildePushforwardAffineIso f M
  let d := tildePushforwardAffineIso f N
  have h : t ≫ d.inv = e.inv ≫ v := tildePushforwardAffineIso_inv_natural f g
  apply (cancel_epi e.inv).mp
  change e.inv ≫ v ≫ d.hom = e.inv ≫ e.hom ≫ t
  calc
    _ = (e.inv ≫ v) ≫ d.hom := (Category.assoc _ _ _).symm
    _ = (t ≫ d.inv) ≫ d.hom := congrArg (fun k ↦ k ≫ d.hom) h.symm
    _ = t := (Category.assoc _ _ _).trans
      ((congrArg (fun k ↦ t ≫ k) d.inv_hom_id).trans (Category.comp_id t))
    _ = _ := (e.inv_hom_id_assoc t).symm

end QtSelection.Geometry.Canonical
