import QtSelection.Geometry.Cohomology.OpenSupportLowerBound
import QtSelection.Geometry.Cohomology.DerivedZeroIsomorphism

/-!
# Ordinary extension and the open support bound

If the structure module extends in degree zero and its first higher direct
image from the open vanishes, the support object has no cohomology below
degree three.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated


namespace QtSelection.Geometry.Cohomology

universe u z

variable {X : Scheme.{u}} [HasDerivedCategory.{z} X.Modules]

private theorem isIso_homologyZero_map_derivedOpenRestrictionUnit
    (W : X.Opens) [HasDerivedCategory.{z} W.toScheme.Modules]
    (h₀ : IsIso ((Scheme.Modules.restrictAdjunction W.ι).unit.app (structureModule X))) :
    IsIso ((DerivedCategory.Plus.homologyFunctor X.Modules 0).map
      ((derivedOpenRestrictionUnit W.ι).app (derivedStructureModulePlus X))) := by
  let H := DerivedCategory.Plus.homologyFunctor X.Modules 0
  have h := isIso_homologyZero_map_rightDerivedFunctorPlus
    (Scheme.Modules.restrictAdjunction W.ι).unit (structureModule X) h₀
  change IsIso (H.map ((derivedOpenRestrictionUnit W.ι).app (derivedStructureModulePlus X)))
  rw [derivedOpenRestrictionUnit, NatTrans.comp_app, NatTrans.comp_app, H.map_comp, H.map_comp]
  infer_instance

/-- The degree-zero ordinary unit and the positive higher direct images
supply the full lower bound for the open support complex. -/
theorem isGE_openSupport_of_extend_and_vanishing
    (W : X.Opens) [HasDerivedCategory.{z} W.toScheme.Modules]
    (h₀ : IsIso ((Scheme.Modules.restrictAdjunction W.ι).unit.app (structureModule X)))
    (bound : ℕ)
    (hvanish : ∀ j : ℕ, 0 < j → j + 1 < bound →
      IsZero (((Scheme.Modules.pushforward W.ι).rightDerived j).obj (structureModule W.toScheme)))
    {S : DerivedCategory.Plus X.Modules} (a : S ⟶ derivedStructureModulePlus X)
    (c : ((Scheme.Modules.restrictFunctor W.ι).rightDerivedFunctorPlus ⋙
      (Scheme.Modules.pushforward W.ι).rightDerivedFunctorPlus).obj
        (derivedStructureModulePlus X) ⟶ S⟦(1 : ℤ)⟧)
    (hT : Triangle.mk a ((derivedOpenRestrictionUnit W.ι).app (derivedStructureModulePlus X)) c ∈
      distTriang _) : S.IsGE (bound : ℤ) :=
  isGE_openSupport_of_homologyZeroIso_and_vanishing W
    (isIso_homologyZero_map_derivedOpenRestrictionUnit W h₀) bound hvanish a c hT

end QtSelection.Geometry.Cohomology
