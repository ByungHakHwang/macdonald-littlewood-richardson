import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.Abelian

/-!
# The actual stalk functor on scheme modules
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

variable {X : Scheme.{u}} {M N : X.Modules}

set_option backward.isDefEq.respectTransparency false in
/-- The additive stalk of a module sheaf with its canonical module structure
over the actual local ring of the scheme. -/
def schemeModuleStalk (M : X.Modules) (x : X) : ModuleCat.{u} (X.presheaf.stalk x) :=
  let _ : Module (X.presheaf.stalk x) (M.presheaf.stalk x) :=
    inferInstanceAs (Module ((X.presheaf : TopCat.Presheaf CommRingCat X).stalk x)
      ↑(TopCat.Presheaf.stalk (C := Ab.{u}) M.val.presheaf x))
  ModuleCat.of (X.presheaf.stalk x) (M.presheaf.stalk x)

set_option backward.isDefEq.respectTransparency false in
theorem schemeModuleStalk_germ_smul (M : X.Modules) (x : X) (U : X.Opens) (hx : x ∈ U)
    (r : Γ(X, U)) (m : Γ(M, U)) :
    (show schemeModuleStalk M x from M.presheaf.germ U x hx (r • m)) =
      X.presheaf.germ U x hx r • (show schemeModuleStalk M x from M.presheaf.germ U x hx m) :=
  PresheafOfModules.germ_smul (R := X.presheaf) M.val x U hx r m

set_option backward.isDefEq.respectTransparency false in
/-- Taking the germ of a module section is semilinear along the germ map of
section rings. -/
def schemeModuleStalkGerm (M : X.Modules) (x : X) (U : X.Opens) (hx : x ∈ U) :
    Γ(M, U) →ₛₗ[(X.presheaf.germ U x hx).hom] schemeModuleStalk M x where
  __ := (M.presheaf.germ U x hx).hom
  map_smul' r m := schemeModuleStalk_germ_smul M x U hx r m

set_option backward.isDefEq.respectTransparency false in
/-- The actual map of additive stalks is linear over the scheme stalk ring. -/
def schemeModuleStalkMap (x : X) (f : M ⟶ N) : schemeModuleStalk M x ⟶ schemeModuleStalk N x := by
  let θ := (TopCat.Presheaf.stalkFunctor Ab x).map f.mapPresheaf
  let μ : schemeModuleStalk M x →+ schemeModuleStalk N x := θ.hom
  let l : schemeModuleStalk M x →ₗ[X.presheaf.stalk x] schemeModuleStalk N x := {
    __ := μ
    map_smul' := by
      intro r m
      obtain ⟨U, hU, a, ha⟩ := X.presheaf.exists_germ_eq r
      obtain ⟨V, hVU, hV, b, hb⟩ := M.presheaf.exists_le_germ_eq m hU
      let s := X.presheaf.map (homOfLE hVU).op a
      have hs : X.presheaf.germ V x hV s = r :=
        (X.presheaf.germ_res_apply (homOfLE hVU) x hV a).trans ha
      have hmap (c : Γ(M, V)) : μ (M.presheaf.germ V x hV c) =
          N.presheaf.germ V x hV (f.app V c) :=
        TopCat.Presheaf.stalkFunctor_map_germ_apply V x hV f.mapPresheaf c
      calc
        μ (r • m) = μ (M.presheaf.germ V x hV (s • b)) :=
          congrArg μ
            (((schemeModuleStalk_germ_smul M x V hV s b).trans (congrArg₂ (· • ·) hs hb)).symm)
        _ = N.presheaf.germ V x hV (f.app V (s • b)) := hmap _
        _ = N.presheaf.germ V x hV (s • f.app V b) :=
          congrArg (fun t : Γ(N, V) ↦ N.presheaf.germ V x hV t) (f.app_smul s b)
        _ = r • μ m :=
          (schemeModuleStalk_germ_smul N x V hV s (f.app V b)).trans
            (congrArg₂ (· • ·) hs ((hmap b).symm.trans (congrArg μ hb))) }
  let f' := ModuleCat.ofHom l
  exact f'

@[simp] theorem schemeModuleStalkMap_germ (x : X) (f : M ⟶ N) (U : X.Opens) (hx : x ∈ U)
    (m : Γ(M, U)) :
    schemeModuleStalkMap x f (M.presheaf.germ U x hx m) = N.presheaf.germ U x hx (f.app U m) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx f.mapPresheaf m

set_option backward.isDefEq.respectTransparency false in
/-- Taking the literal stalk of a scheme module and of its morphisms. -/
def schemeModuleStalkFunctor (X : Scheme.{u}) (x : X) : X.Modules ⥤ ModuleCat.{u} (X.presheaf.stalk x) where
  obj M := schemeModuleStalk M x
  map f := schemeModuleStalkMap x f
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    obtain ⟨U, hU, s, hs⟩ := M.presheaf.exists_germ_eq v
    change schemeModuleStalkMap x (𝟙 M) v = v
    rw [← hs, schemeModuleStalkMap_germ]
    rfl
  map_comp {M N P} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    obtain ⟨U, hU, s, hs⟩ := M.presheaf.exists_germ_eq v
    change schemeModuleStalkMap x (f ≫ g) v = schemeModuleStalkMap x g (schemeModuleStalkMap x f v)
    rw [← hs, schemeModuleStalkMap_germ, schemeModuleStalkMap_germ, schemeModuleStalkMap_germ]
    rfl

set_option backward.isDefEq.respectTransparency false in
instance (X : Scheme.{u}) (x : X) : (schemeModuleStalkFunctor X x).Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    obtain ⟨U, hU, s, hs⟩ := M.presheaf.exists_germ_eq v
    change schemeModuleStalkMap x (f + g) v = schemeModuleStalkMap x f v + schemeModuleStalkMap x g v
    rw [← hs, schemeModuleStalkMap_germ, schemeModuleStalkMap_germ, schemeModuleStalkMap_germ]
    exact (N.presheaf.germ U x hU).hom.map_add _ _

end QtSelection.Geometry.Canonical
