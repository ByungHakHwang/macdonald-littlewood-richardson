import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The pullback adjunction unit on an open square
-/

noncomputable section

set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Canonical

universe u

variable {X Y X' Y' : Scheme.{u}} (f : Y ⟶ X) (g : Y' ⟶ X')
  (i : X' ⟶ X) (j : Y' ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
  (h : j ≫ f = g ≫ i)

local notation "L" => Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor j
local notation "L'" => Scheme.Modules.restrictFunctor i ⋙ Scheme.Modules.pullback g
local notation "P" => Scheme.Modules.pushforward j ⋙ Scheme.Modules.pushforward f
local notation "P'" => Scheme.Modules.pushforward g ⋙ Scheme.Modules.pushforward i
local notation "A" => (Scheme.Modules.pullbackPushforwardAdjunction f).comp (Scheme.Modules.restrictAdjunction j)
local notation "A'" => (Scheme.Modules.restrictAdjunction i).comp (Scheme.Modules.pullbackPushforwardAdjunction g)

/-- The direct images along the two composites of the open square. -/
def schemeModulePushforwardOpenSquareIso : P ≅ P' :=
  Scheme.Modules.pushforwardComp j f ≪≫ Scheme.Modules.pushforwardCongr h ≪≫
    (Scheme.Modules.pushforwardComp g i).symm

/-- Restricting the pullback to an open square agrees with first
restricting the original module and then pulling back. -/
def schemeModulePullbackOpenSquareIso : L ≅ L' :=
  (A).leftAdjointUniq ((A').ofNatIsoRight (schemeModulePushforwardOpenSquareIso f g i j h).symm)

/-- The open-square comparison carries the original pullback unit to the
unit of the restricted pullback. -/
theorem schemeModulePullbackOpenSquareIso_unit (M : X.Modules) :
    (A).unit.app M ≫ (P).map ((schemeModulePullbackOpenSquareIso f g i j h).hom.app M) =
      (A').unit.app M ≫ (schemeModulePushforwardOpenSquareIso f g i j h).inv.app ((L').obj M) :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ M

end QtSelection.Geometry.Canonical
