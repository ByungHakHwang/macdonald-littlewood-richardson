import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Direct images along open immersions preserve injective modules

Restriction along an open immersion takes monomorphisms to
monomorphisms on sections. The restriction/direct-image adjunction then
gives preservation of injective objects.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace QtSelection.Geometry.Cohomology

universe u

variable {X Y : Scheme.{u}}

private theorem mono_of_mono_on_sections {M N : X.Modules} (a : M ⟶ N)
    (h : ∀ U, Mono (a.app U)) : Mono a := by
  constructor
  intro Z b c e
  apply Scheme.Modules.hom_ext
  intro U
  have := h U
  apply (cancel_mono (a.app U)).1
  simpa only [← Scheme.Modules.Hom.comp_app] using congrArg (fun v : Z ⟶ N ↦ v.app U) e

private theorem mono_on_sections {M N : X.Modules} (a : M ⟶ N) [Mono a]
    (U : X.Opens) : Mono (a.app U) := by
  have := (Scheme.Modules.toPresheaf X).map_mono a
  exact ((evaluation X.Opensᵒᵖ AddCommGrpCat.{u}).obj (op U)).map_mono
    ((Scheme.Modules.toPresheaf X).map a)

/-- Restriction along an open immersion preserves monomorphisms of sheaves
of modules. -/
theorem openRestriction_preservesMonomorphisms (j : Y ⟶ X) [IsOpenImmersion j] :
    (Scheme.Modules.restrictFunctor j).PreservesMonomorphisms where
  preserves a _ := mono_of_mono_on_sections _ fun U ↦
    mono_on_sections a (j ''ᵁ U)

/-- Direct image along an open immersion preserves injective sheaves of
modules. -/
theorem openPushforward_preservesInjectiveObjects (j : Y ⟶ X) [IsOpenImmersion j] :
    (Scheme.Modules.pushforward j).PreservesInjectiveObjects := by
  have := openRestriction_preservesMonomorphisms j
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Scheme.Modules.restrictAdjunction j)

end QtSelection.Geometry.Cohomology
