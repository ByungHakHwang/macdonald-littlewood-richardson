import QtSelection.Geometry.Cohomology.ComplementSectionExtension
import QtSelection.Geometry.Cohomology.OpenSupportFromAdjunction
import QtSelection.Geometry.Cohomology.RegularSequenceVanishing
import QtSelection.Geometry.Punctual.FlatQuasiFiniteStalkDepth

/-!
# Depth bounds for structure sheaf support complexes
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace QtSelection.Geometry.Cohomology

universe u z

variable {X : Scheme.{u}}

/-- If the complement has depth at least `bound`, its derived structure
support complex has no cohomology in degrees below `bound`. -/
theorem isGE_openSupport_of_complement_depth [IsLocallyNoetherian X]
    [HasDerivedCategory.{z} X.Modules] (W : X.Opens)
    [HasDerivedCategory.{z} W.toScheme.Modules] (bound : ℕ) (hb : 2 ≤ bound)
    (hDepth : ∀ (U : X.Opens) (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)),
      hU.fromSpec p ∉ W →
      (bound : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p.asIdeal)
        (LocalizedModule.AtPrime p.asIdeal Γ(X, U))))
    {S : DerivedCategory.Plus X.Modules} (a : S ⟶ derivedStructureModulePlus X)
    (c : ((Scheme.Modules.restrictFunctor W.ι).rightDerivedFunctorPlus ⋙
      (Scheme.Modules.pushforward W.ι).rightDerivedFunctorPlus).obj
        (derivedStructureModulePlus X) ⟶ S⟦(1 : ℤ)⟧)
    (hT : Triangle.mk a ((derivedOpenRestrictionUnit W.ι).app (derivedStructureModulePlus X)) c ∈
      distTriang _) : S.IsGE (bound : ℤ) := by
  have h₀ := isIso_openStructureRestrictionUnit_of_complement_depth W (fun U hU p hp ↦
    le_trans (ENat.natCast_le_natCast.mpr hb) (hDepth U hU p hp))
  apply isGE_openSupport_of_extend_and_vanishing W h₀ bound _ a c hT
  intro j hj hjb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  apply isZero_succRightDerivedOpenStructurePushforward_of_complement_depth W k
  intro U hU p hp
  exact le_trans (ENat.natCast_le_natCast.mpr (by omega)) (hDepth U hU p hp)

/-- An open restriction admits a support triangle with the lower bound
coming from depth at the actual structure stalks of its complement. -/
theorem exists_openSupportTriangle_of_stalk_depth [IsLocallyNoetherian X]
    [HasDerivedCategory.{z} X.Modules] (W : X.Opens)
    [HasDerivedCategory.{z} W.toScheme.Modules] (bound : ℕ) (hb : 2 ≤ bound)
    (hDepth : ∀ x : X, x ∉ W →
      (bound : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x))) :
    ∃ (S : DerivedCategory.Plus X.Modules) (a : S ⟶ derivedStructureModulePlus X)
      (c : ((Scheme.Modules.restrictFunctor W.ι).rightDerivedFunctorPlus ⋙
        (Scheme.Modules.pushforward W.ι).rightDerivedFunctorPlus).obj
          (derivedStructureModulePlus X) ⟶ S⟦(1 : ℤ)⟧),
      Triangle.mk a ((derivedOpenRestrictionUnit W.ι).app (derivedStructureModulePlus X)) c ∈
        distTriang _ ∧ S.IsGE (bound : ℤ) := by
  obtain ⟨S, a, c, hT⟩ := distinguished_cocone_triangle₁
    ((derivedOpenRestrictionUnit W.ι).app (derivedStructureModulePlus X))
  refine ⟨S, a, c, hT, isGE_openSupport_of_complement_depth W bound hb ?_ a c hT⟩
  intro U hU p hp
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  rw [atPrime_depth_eq_stalk_depth_of_openAffine hU.fromSpec p]
  exact hDepth _ hp

end QtSelection.Geometry.Cohomology
