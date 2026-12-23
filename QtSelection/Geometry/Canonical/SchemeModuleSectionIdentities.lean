import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Isomorphisms and squares of sheaves of modules on sections

These identities hold for arbitrary schemes and modules. A use at a concrete chart supplies its
large isomorphisms as named constants, so the kernel does not unfold them.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Canonical

universe u

variable {X Y : Scheme.{u}}

theorem schemeModuleIso_hom_app_inv_app {M N : X.Modules} (e : M ≅ N) (U : X.Opens)
    (x : Γ(N, U)) : e.hom.app U (e.inv.app U x) = x :=
  congr($(e.inv_hom_id).app U x)

theorem schemeModuleIso_inv_app_hom_app {M N : X.Modules} (e : M ≅ N) (U : X.Opens)
    (x : Γ(M, U)) : e.inv.app U (e.hom.app U x) = x :=
  congr($(e.hom_inv_id).app U x)

theorem schemeModule_comp_app_apply {M N P : X.Modules} (f : M ⟶ N) (g : N ⟶ P) (U : X.Opens)
    (x : Γ(M, U)) : (f ≫ g).app U x = g.app U (f.app U x) :=
  rfl

/-- The value of an isomorphism `s = a ≪≫ F.mapIso e ≪≫ q.symm` on a section, from the three
separate values. -/
theorem schemeModuleIso_app_of_eq_trans_mapIso {M Q : X.Modules} {N P : Y.Modules}
    (F : Y.Modules ⥤ X.Modules) {s : M ≅ Q} {a : M ≅ F.obj N} {e : N ≅ P} {q : Q ≅ F.obj P}
    (hs : s = a ≪≫ F.mapIso e ≪≫ q.symm) (U : X.Opens)
    {z : Γ(M, U)} {y : Γ(Q, U)} {w : Γ(F.obj N, U)} (ha : a.hom.app U z = w)
    (he : (F.map e.hom).app U w = q.hom.app U y) : s.hom.app U z = y := by
  subst hs
  change q.inv.app U ((F.map e.hom).app U (a.hom.app U z)) = y
  rw [ha, he, schemeModuleIso_inv_app_hom_app]

/-- A commutative square over an open immersion, read on sections. -/
theorem schemeModule_restrict_square_app (j : X ⟶ Y) [IsOpenImmersion j] {M P : Y.Modules}
    {M' P' : X.Modules} {f : M ⟶ P} {u : P.restrict j ⟶ P'} {e : M.restrict j ⟶ M'}
    {q : M' ⟶ P'} (h : (Scheme.Modules.restrictFunctor j).map f ≫ u = e ≫ q) (U : X.Opens)
    (x : Γ(M.restrict j, U)) : u.app U (f.app (j ''ᵁ U) x) = q.app U (e.app U x) :=
  congr($(h).app U x)

/-- A commutative square over an open immersion, evaluated at an inverse coordinate section. -/
theorem schemeModule_restrict_square_inv_app (j : X ⟶ Y) [IsOpenImmersion j] {M P : Y.Modules}
    {M' P' : X.Modules} {f : M ⟶ P} {u : P.restrict j ⟶ P'} {e : M.restrict j ≅ M'}
    {q : M' ⟶ P'} (h : (Scheme.Modules.restrictFunctor j).map f ≫ u = e.hom ≫ q) (U : X.Opens)
    (x : Γ(M', U)) : u.app U (f.app (j ''ᵁ U) (e.inv.app U x)) = q.app U x :=
  (schemeModule_restrict_square_app j h U (e.inv.app U x)).trans
    (congrArg (q.app U) (schemeModuleIso_hom_app_inv_app e U x))

/-- Two maps agree at the section of the inverse composite when they agree at its generator. -/
theorem schemeModuleIso_trans_inv_comp_app_eq {M N P Q : X.Modules} (e : M ≅ N) (q : N ≅ P)
    (f : M ⟶ Q) (g : N ⟶ Q) (U : X.Opens) {x : Γ(M, U)} {y : Γ(N, U)} {t : Γ(P, U)}
    (hx : e.hom.app U x = y) (hy : q.hom.app U y = t) (h : f.app U x = g.app U y) :
    ((e ≪≫ q).inv ≫ f).app U t = ((e ≪≫ q).inv ≫ e.hom ≫ g).app U t := by
  subst hx hy
  have hr : (e ≪≫ q).inv.app U (q.hom.app U (e.hom.app U x)) = x :=
    schemeModuleIso_inv_app_hom_app (e ≪≫ q) U x
  simp only [schemeModule_comp_app_apply, hr, h]

/-- Two transports along equal opens compose to the direct transport. -/
theorem schemeModule_presheaf_map_eqToHom_eqToHom (M : X.Modules) {U V W : X.Opens} (h : U = V)
    (h' : V = W) (h'' : U = W) (x : Γ(M, W)) :
    M.presheaf.map (eqToHom h).op (M.presheaf.map (eqToHom h').op x) =
      M.presheaf.map (eqToHom h'').op x := by
  subst h h'
  exact congr($(M.presheaf.map_id _) (M.presheaf.map (𝟙 _).op x))

/-- The linear map of an isomorphism of modules and its underlying function have the same values. -/
theorem moduleIso_hom_hom_apply {T : Type u} [Ring T] {A N : ModuleCat.{u} T} (r : A ≅ N) (x : A) :
    r.hom.hom x = r.hom x :=
  rfl

/-- A value of an isomorphism of modules, read through an equal isomorphism. The equalities are
separate hypotheses, so a use compares the two isomorphisms and the two targets only once. -/
theorem moduleIso_hom_apply_of_heq {T : Type u} [Ring T] {A N₁ N₂ : ModuleCat.{u} T} (hN : N₁ = N₂)
    {r : A ≅ N₁} {r' : A ≅ N₂} (hr : HEq r r') {x x' : A} (hx : x = x') {v : N₁} {v' : N₂}
    (h : r'.hom x' = v') (hv : HEq v v') : r.hom x = v := by
  subst hN hx
  cases hr
  cases hv
  exact h

end QtSelection.Geometry.Canonical
