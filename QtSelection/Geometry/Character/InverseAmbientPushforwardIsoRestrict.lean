import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Restriction of modules along a scheme isomorphism
-/

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace QtSelection.Geometry.Character

universe u

/-- Restriction along a scheme isomorphism is pushforward along its inverse. -/
def inverseAmbientPushforwardIsoRestrict {X B : Scheme.{u}} (e : X ≅ B) :
    Scheme.Modules.pushforward e.inv ≅ Scheme.Modules.restrictFunctor e.hom :=
  let F := Scheme.Modules.pushforward e.inv
  let G := Scheme.Modules.pushforward e.hom
  let R := Scheme.Modules.restrictFunctor e.hom
  (Functor.rightUnitor F).symm ≪≫
    Functor.isoWhiskerLeft F (Scheme.Modules.restrictFunctorAdjCounitIso e.hom).symm ≪≫
    (Functor.associator F G R).symm ≪≫
    Functor.isoWhiskerRight
      (Scheme.Modules.pushforwardComp e.inv e.hom ≪≫
        Scheme.Modules.pushforwardCongr e.inv_hom_id ≪≫ Scheme.Modules.pushforwardId B) R ≪≫
    Functor.leftUnitor R

end QtSelection.Geometry.Character
