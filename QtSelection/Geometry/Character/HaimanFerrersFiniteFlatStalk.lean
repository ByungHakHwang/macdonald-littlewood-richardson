import QtSelection.Geometry.Canonical.FiniteFlatPushforwardStalk
import QtSelection.Geometry.Character.HaimanFerrersBaseChange

/-!
# Structure direct-image stalks in the localized Haiman diagram
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Character

open Canonical MonomialChart.Atlas MonomialChart.Representable

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "N" => haimanFerrersOrdinary K E T
local notation "Y" => haimanFerrersOrdered K E T
local notation "P" => Functor.obj (Scheme.Modules.pushforward (haimanFerrersToOrdinary K E T))
  (SheafOfModules.unit (Scheme.ringCatSheaf (Y)))
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]
  {k : ℕ} (E : FerrersIndex.{u} ((k + 1) + 1))
  (T : Type u) [CommRing T] [Algebra (CoordinateRing K (ferrersWords E)) T]
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- After the predecessor flatness step, the ordered structure direct
image in the Haiman diagram is finite free at every ordinary stalk. -/
theorem finiteFreeStalk_haimanFerrersStructurePushforward (x : N) :
    Module.Finite ((N).presheaf.stalk x) (schemeModuleStalk P x) ∧
      Module.Free ((N).presheaf.stalk x) (schemeModuleStalk P x) :=
  finiteFreeStalk_finiteFlatStructurePushforward (haimanFerrersToOrdinary K E T) x

end QtSelection.Geometry.Character
