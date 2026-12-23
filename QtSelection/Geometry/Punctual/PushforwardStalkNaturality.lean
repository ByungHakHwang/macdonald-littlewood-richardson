import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# The scalar structure map under an isomorphism of source schemes
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Punctual

universe u

set_option backward.isDefEq.respectTransparency false

variable {X Y S : Scheme.{u}} (e : X ≅ Y) (f : X ⟶ S) (g : Y ⟶ S) (he : e.hom ≫ g = f)

/-- An isomorphism over the base identifies the pushforwards of the structure presheaves. -/
def pushforwardPresheafIsoOfSourceIso : (f.base _* X.presheaf) ≅ (g.base _* Y.presheaf) := by
  let η : Y.presheaf ≅ e.hom.base _* X.presheaf := NatIso.ofComponents
    (fun U ↦ asIso (e.hom.app U.unop)) (fun i ↦ e.hom.naturality i)
  have hbase : e.hom.base ≫ g.base = f.base := (Scheme.Hom.comp_base _ _).symm.trans
    (congrArg (fun j : X ⟶ S ↦ j.base) he)
  exact ((TopCat.Presheaf.pushforward CommRingCat g.base).mapIso η ≪≫
    (TopCat.Presheaf.Pushforward.comp e.hom.base g.base X.presheaf).symm ≪≫
    TopCat.Presheaf.pushforwardEq hbase X.presheaf).symm

/-- This comparison preserves the natural algebra structure map from the base sheaf. -/
theorem pushforwardPresheafIsoOfSourceIso_c :
    f.c ≫ (pushforwardPresheafIsoOfSourceIso e f g he).hom = g.c := by
  let iso := pushforwardPresheafIsoOfSourceIso e f g he
  have hInv : g.c ≫ iso.inv = f.c := by
    subst f
    ext U : 1
    change g.app U ≫ _ = (e.hom ≫ g).app U
    simp [iso, pushforwardPresheafIsoOfSourceIso, Scheme.Hom.comp_app]
  rw [← hInv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The native stalk comparison induced by an isomorphism over the base. -/
def pushforwardStalkIsoOfSourceIso (p : S) :
    (f.base _* X.presheaf).stalk p ≅ (g.base _* Y.presheaf).stalk p :=
  (TopCat.Presheaf.stalkFunctor CommRingCat p).mapIso (pushforwardPresheafIsoOfSourceIso e f g he)

/-- Its map at a stalk commutes with the algebra structure map from the base stalk. -/
theorem pushforwardStalkIsoOfSourceIso_c (p : S) :
    (TopCat.Presheaf.stalkFunctor CommRingCat p).map f.c ≫
      (pushforwardStalkIsoOfSourceIso e f g he p).hom =
        (TopCat.Presheaf.stalkFunctor CommRingCat p).map g.c := by
  rw [pushforwardStalkIsoOfSourceIso, Functor.mapIso_hom, ← Functor.map_comp,
    pushforwardPresheafIsoOfSourceIso_c]

end QtSelection.Geometry.Punctual
