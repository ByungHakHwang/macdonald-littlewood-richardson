import QtSelection.Geometry.Canonical.ClosedImmersionModuleStalk
import QtSelection.Geometry.Canonical.FiniteFlatPushforwardStalk
import QtSelection.Geometry.Canonical.SchemeModuleStalkExtConcentration

/-!
# Off-degree Ext of a finite flat structure module on a closed subscheme
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian RingTheory.Sequence

namespace QtSelection.Geometry.Canonical

universe u

set_option maxHeartbeats 1800000

set_option quotPrecheck false
set_option hygiene false
local notation "P" => Functor.obj (Scheme.Modules.pushforward p)
  (SheafOfModules.unit (Scheme.ringCatSheaf Y))
local notation "F" => Functor.obj (Scheme.Modules.pushforward i) P
set_option hygiene true

variable {X Y Z : Scheme.{u}} (p : Y ⟶ X) (i : X ⟶ Z)
  [IsFinite p] [Flat p] [IsClosedImmersion i]

/-- At a point of the closed subscheme, the Ext of the actual iterated
structure direct-image stalk is computed using a finite free quotient module. -/
theorem extClosedFiniteFlatStructureStalk_subsingleton_of_regular (x : X)
    [IsNoetherianRing (Z.presheaf.stalk (i x))] {q : ℕ}
    (a : Fin q → Z.presheaf.stalk (i x))
    (hGen : Ideal.ofList (List.ofFn a) = RingHom.ker (i.stalkMap x).hom)
    (hReg : IsRegular (Z.presheaf.stalk (i x)) (List.ofFn a)) (n : ℕ) (hn : n ≠ q) :
    Subsingleton (Ext (schemeModuleStalk F (i x))
      (ModuleCat.of (Z.presheaf.stalk (i x)) (Z.presheaf.stalk (i x))) n) := by
  let R := Z.presheaf.stalk (i x)
  let S := X.presheaf.stalk x
  let E := schemeModuleStalk P x
  let : Algebra R S := (i.stalkMap x).hom.toAlgebra
  let : Module R E := Module.compHom E (i.stalkMap x).hom
  let : IsScalarTower R S E := IsScalarTower.of_compHom R S E
  let h := finiteFreeStalk_finiteFlatStructurePushforward p x
  let : Module.Finite S E := h.1
  let : Module.Free S E := h.2
  let b := (Module.finBasis S E).reindex
    (Equiv.ulift.symm : Fin (Module.finrank S E) ≃ ULift.{u} (Fin (Module.finrank S E)))
  have hExt : Subsingleton (Ext (ModuleCat.of R E) (ModuleCat.of R R) n) :=
    extFiniteFreeRegularQuotient_subsingleton_of_ne a hGen (i.stalkMap_surjective x) hReg b n hn
  let M := ModuleCat.of R R
  let G := (linearExtFunctor R (ModuleCat.{u} R) n).flip.obj M
  let e := closedImmersionModulePushforwardStalkIso i P x
  let : Subsingleton (G.obj (Opposite.op ((ModuleCat.restrictScalars (i.stalkMap x).hom).obj E))) := by
    change Subsingleton (Ext (ModuleCat.of R E) M n)
    exact hExt
  exact (G.mapIso e.op).toLinearEquiv.symm.injective.subsingleton

/-- When all closed-immersion equation lists have length `q`, the native
iterated direct-image stalk has Ext concentrated in degree `q`, including
at ambient points outside the image. -/
theorem extClosedFiniteFlatStructureStalk_subsingleton [∀ y : Z, IsNoetherianRing (Z.presheaf.stalk y)]
    (q : ℕ) (hEq : ∀ x : X, ∃ a : List (Z.presheaf.stalk (i x)), a.length = q ∧
      Ideal.ofList a = RingHom.ker (i.stalkMap x).hom ∧ IsRegular (Z.presheaf.stalk (i x)) a)
    (y : Z) (n : ℕ) (hn : n ≠ q) :
    Subsingleton (Ext (schemeModuleStalk F y) (ModuleCat.of (Z.presheaf.stalk y) (Z.presheaf.stalk y)) n) := by
  by_cases hy : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := hy
    obtain ⟨a, hLen, hGen, hReg⟩ := hEq x
    have h := List.ofFn_get a
    exact extClosedFiniteFlatStructureStalk_subsingleton_of_regular p i x a.get
      (h.symm ▸ hGen) (h.symm ▸ hReg) n (hLen.symm ▸ hn)
  · exact ext_subsingleton_of_isZero_left (closedImmersionModulePushforwardStalk_isZero i P y hy) _ n

end QtSelection.Geometry.Canonical
