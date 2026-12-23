import QtSelection.Geometry.Character.LeftDerivedPrecomposition
import QtSelection.Geometry.Character.LeftDerivedPostcomposition
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Monoidal.Tor

/-!
# Point Tor and flat extension of scalars
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace QtSelection.Geometry.Koszul

open Character

universe u


variable {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
variable (f : R →+* S) (g : S →+* A)

local instance extendScalarsAdditive {B C : Type u} [CommRing B] [CommRing C]
    (k : B →+* C) : (ModuleCat.extendScalars.{u, u, u} k).Additive := by
  let F := ModuleCat.extendScalars.{u, u, u} k
  let : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact Functor.additive_of_preservesBinaryBiproducts F

/-- Extension to the point's coefficient ring computes point Tor with its
coefficient-module structure. -/
def pointTorOver {B C : Type u} [CommRing B] [CommRing C] (k : B →+* C) (d : ℕ) :
    ModuleCat.{u} B ⥤ ModuleCat.{u} C :=
  (ModuleCat.extendScalars k).leftDerived d

/-- Point Tor over the coefficient ring is unchanged by flat extension of the
base, naturally in the module whose derived fibre is taken. -/
def pointTorOver_flatBaseChange (hf : f.Flat) (d : ℕ) :
    pointTorOver (g.comp f) d ≅ ModuleCat.extendScalars f ⋙ pointTorOver g d := by
  let F := ModuleCat.extendScalars.{u, u, u} f
  let G := ModuleCat.extendScalars.{u, u, u} g
  let : PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let : F.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj f)
  let α := ModuleCat.extendScalarsComp f g
  let β : (ModuleCat.extendScalars (g.comp f)).leftDerived d ≅ (F ⋙ G).leftDerived d :=
    { hom := NatTrans.leftDerived α.hom d
      inv := NatTrans.leftDerived α.inv d
      hom_inv_id := by rw [← NatTrans.leftDerived_comp, α.hom_inv_id, NatTrans.leftDerived_id]
      inv_hom_id := by rw [← NatTrans.leftDerived_comp, α.inv_hom_id, NatTrans.leftDerived_id] }
  exact β ≪≫ leftDerivedPrecompIso F G d

/-- Restricting the coefficient-module structure of point Tor recovers
the ordinary monoidal Tor of the base module category. -/
def torPointRestrictIso (d : ℕ) :
    let : Algebra S A := g.toAlgebra
    (Tor (ModuleCat.{u} S) d).obj (ModuleCat.of S A) ≅
      pointTorOver g d ⋙ ModuleCat.restrictScalars g := by
  let : Algebra S A := g.toAlgebra
  change ((tensoringLeft (ModuleCat.{u} S)).obj (ModuleCat.of S A)).leftDerived d ≅ _
  exact leftDerivedPostcompIso (ModuleCat.extendScalars g) (ModuleCat.restrictScalars g) d

end QtSelection.Geometry.Koszul
