import QtSelection.Geometry.Cohomology.DerivedOpenExtension

/-!
# The lower bound on an open support triangle

If the structure module extends in degree zero and its positive higher
direct images from the open vanish through degree `d`, the support
object has no cohomology below degree `d + 2`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory.HomologySequence HomologicalComplex

namespace QtSelection.Geometry.Cohomology

universe u z

variable {X : Scheme.{u}} [HasDerivedCategory.{z} X.Modules]

/-- The support triangle has the lower cohomology bound supplied by
extension in degree zero and the vanishing of positive higher images
from the open through the indicated range. -/
theorem isGE_openSupport_of_homologyZeroIso_and_vanishing
    (W : X.Opens) [HasDerivedCategory.{z} W.toScheme.Modules]
    (h₀ : IsIso ((DerivedCategory.Plus.homologyFunctor X.Modules 0).map
      ((derivedOpenRestrictionUnit W.ι).app (derivedStructureModulePlus X))))
    (bound : ℕ)
    (hvanish : ∀ j : ℕ, 0 < j → j + 1 < bound →
      IsZero (((Scheme.Modules.pushforward W.ι).rightDerived j).obj (structureModule W.toScheme)))
    {S : DerivedCategory.Plus X.Modules} (a : S ⟶ derivedStructureModulePlus X)
    (c : ((Scheme.Modules.restrictFunctor W.ι).rightDerivedFunctorPlus ⋙
      (Scheme.Modules.pushforward W.ι).rightDerivedFunctorPlus).obj
        (derivedStructureModulePlus X) ⟶ S⟦(1 : ℤ)⟧)
    (hT : Triangle.mk a ((derivedOpenRestrictionUnit W.ι).app (derivedStructureModulePlus X)) c ∈
      distTriang _) : S.IsGE (bound : ℤ) := by
  let A := derivedStructureModulePlus X
  let B := ((Scheme.Modules.restrictFunctor W.ι).rightDerivedFunctorPlus ⋙
      (Scheme.Modules.pushforward W.ι).rightDerivedFunctorPlus).obj A
  let φ : A ⟶ B := (derivedOpenRestrictionUnit W.ι).app A
  let L := (DerivedCategory.Plus.ι : DerivedCategory.Plus X.Modules ⥤ DerivedCategory X.Modules)
  let T := L.mapTriangle.obj (Triangle.mk a φ c)
  have hT' : T ∈ distTriang _ := L.map_distinguished _ hT
  let I := injectiveResolution (structureModule W.toScheme)
  let eB : L.obj B ≅ structureDirectImage W.ι I :=
    L.mapIso ((Scheme.Modules.pushforward W.ι).rightDerivedFunctorPlus.mapIso
      (derivedRestrictionStructureIso W.ι)) ≪≫
    structureDirectImagePlusIso W.ι I
  have hA (i : ℤ) (hi : i ≠ 0) :
      IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj T.obj₂) :=
    (isZero_single_obj_homology (ComplexShape.up ℤ) 0 (structureModule X) i hi).of_iso
      ((DerivedCategory.homologyFunctorFactors X.Modules i).app _)
  have hB (i : ℤ) (hi : i < 0) :
      IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj T.obj₃) :=
    (isZero_structureDirectImageHomology_of_neg W.ι I i hi).of_iso
      ((DerivedCategory.homologyFunctor X.Modules i).mapIso eB)
  have hφ : IsIso ((DerivedCategory.homologyFunctor X.Modules 0).map T.mor₂) :=
    h₀
  apply (DerivedCategory.Plus.isGE_ι_obj_iff S (bound : ℤ)).mp
  apply (DerivedCategory.isGE_iff (L.obj S) (bound : ℤ)).mpr
  intro i hi
  change IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj T.obj₁)
  rcases (show i < 0 ∨ i = 0 ∨ i = 1 ∨ 1 < i by omega) with hneg | rfl | rfl | hpos
  · exact (exact₁ T hT' (i - 1) i (by omega)).isZero_of_both_isZero
      (hB (i - 1) (by omega)) (hA i (by omega))
  · have h := (mono_homologyMap_mor₁_iff T hT' (-1) 0 (by decide)).2
      ((hB (-1) (by decide)).eq_of_src _ _)
    have hz := (mono_homologyMap_mor₂_iff T hT' 0).1
      (inferInstanceAs (Mono ((DerivedCategory.homologyFunctor X.Modules 0).map T.mor₂)))
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono ((DerivedCategory.homologyFunctor X.Modules 0).map T.mor₁)).mp
    simp only [hz, Limits.comp_zero]
  · have hz := (epi_homologyMap_mor₂_iff T hT' 0 1 (by decide)).1
      (inferInstanceAs (Epi ((DerivedCategory.homologyFunctor X.Modules 0).map T.mor₂)))
    have h := (exact₁ T hT' 0 1 (by decide)).epi_f ((hA 1 (by decide)).eq_of_tgt _ _)
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_epi (δ T 0 1 (by decide))).mp
    simp only [hz, Limits.zero_comp]
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i - 1 by omega)
    have hBj : IsZero ((DerivedCategory.homologyFunctor X.Modules (j : ℤ)).obj T.obj₃) :=
      ((hvanish j (by omega) (by omega)).of_iso (structureDirectImageHomologyIso W.ι I j)).of_iso
        ((DerivedCategory.homologyFunctor X.Modules (j : ℤ)).mapIso eB)
    rw [← hj] at hBj
    exact (exact₁ T hT' (i - 1) i (by omega)).isZero_of_both_isZero hBj (hA i (by omega))

end QtSelection.Geometry.Cohomology
