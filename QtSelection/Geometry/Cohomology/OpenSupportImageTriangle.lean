import QtSelection.Geometry.Cohomology.OpenSupportPushforward
import QtSelection.Geometry.Cohomology.FlasqueDirectImage

/-!
# Direct image of the open support triangle

The open unit on the direct image is related to the direct image of the
open unit on the source. Thus the lower bound for the support complex in
the source also holds for the support of its derived image.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace QtSelection.Geometry.Cohomology

universe u z

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (U : X.Opens)
  [HasDerivedCategory.{z} X.Modules] [HasDerivedCategory.{z} Y.Modules]
  [HasDerivedCategory.{z} U.toScheme.Modules]
  [HasDerivedCategory.{z} (f ⁻¹ᵁ U).toScheme.Modules]

set_option quotPrecheck false

local notation "V" => f ⁻¹ᵁ U
local notation "F" => (Scheme.Modules.pushforward f).rightDerivedFunctorPlus
local notation "E" => (Scheme.Modules.restrictFunctor U.ι).rightDerivedFunctorPlus ⋙
  (Scheme.Modules.pushforward U.ι).rightDerivedFunctorPlus
local notation "E'" => (Scheme.Modules.restrictFunctor (V).ι).rightDerivedFunctorPlus ⋙
  (Scheme.Modules.pushforward (V).ι).rightDerivedFunctorPlus
local notation "η" => derivedOpenRestrictionUnit U.ι
local notation "η'" => derivedOpenRestrictionUnit (V).ι

/-- Pushforward of the source unit and the unit of the derived image agree
through the open comparison isomorphism. -/
theorem exists_openSupportUnitIso (M : DerivedCategory.Plus Y.Modules) :
    ∃ e : (E).obj ((F).obj M) ≅ (F).obj ((E').obj M),
      (η).app ((F).obj M) ≫ e.hom = (F).map ((η').app M) := by
  obtain ⟨n, hn⟩ := M.property
  have := (DerivedCategory.Plus.isGE_ι_obj_iff M n).mp hn
  obtain ⟨I, _, ⟨a⟩⟩ := M.exists_injective_nonempty_iso n
  let K := (InjectiveObject.ι Y.Modules).mapCochainComplexPlus.obj I
  let D := DerivedCategory.Plus.Q.obj K
  obtain ⟨e, he⟩ := exists_openSupportUnitIso_of_injectiveComplex f U K
    (fun i ↦ (I.obj.X i).property) (by
      apply isIso_rightDerivedFunctorPlusUnit_app_of_flasque
      intro i
      let : Injective (K.obj.X i) := (I.obj.X i).property
      exact isFlasqueModule_restrict U.ι _ (isFlasqueModule_pushforward f _
        (isFlasqueModule_of_injective (K.obj.X i))))
  let b : (E).obj ((F).obj D) ≅ (E).obj ((F).obj M) := (E).mapIso ((F).mapIso a)
  let c : (F).obj ((E').obj D) ≅ (F).obj ((E').obj M) := (F).mapIso ((E').mapIso a)
  have hb := (η).naturality ((F).map a.hom)
  change (F).map a.hom ≫ (η).app ((F).obj M) = (η).app ((F).obj D) ≫ b.hom at hb
  have hc := (F).congr_map ((η').naturality a.hom)
  change (F).map (a.hom ≫ (η').app M) =
    (F).map ((η').app D ≫ (E').map a.hom) at hc
  simp only [Functor.map_comp] at hc
  change (F).map a.hom ≫ (F).map ((η').app M) =
    (F).map ((η').app D) ≫ c.hom at hc
  refine ⟨b.symm ≪≫ e ≪≫ c, ?_⟩
  apply (cancel_epi ((F).map a.hom)).mp
  change (F).map a.hom ≫ (η).app ((F).obj M) ≫ (b.inv ≫ (e.hom ≫ c.hom)) =
    (F).map a.hom ≫ (F).map ((η').app M)
  rw [reassoc_of% hb, Iso.hom_inv_id_assoc, reassoc_of% he, hc]

/-- A source support triangle induces a support triangle for the same
open restriction on the derived direct image. -/
theorem exists_derivedOpenSupportPushforwardTriangle
    {S M : DerivedCategory.Plus Y.Modules} (a : S ⟶ M)
    (c : (E').obj M ⟶ S⟦(1 : ℤ)⟧)
    (hT : Triangle.mk a ((η').app M) c ∈ distTriang _) :
    ∃ c' : (E).obj ((F).obj M) ⟶ ((F).obj S)⟦(1 : ℤ)⟧,
      Triangle.mk ((F).map a) ((η).app ((F).obj M)) c' ∈ distTriang _ := by
  let T := Triangle.mk a ((η').app M) c
  obtain ⟨e, he⟩ := exists_openSupportUnitIso f U M
  refine ⟨e.hom ≫ ((F).mapTriangle.obj T).mor₃, ?_⟩
  refine isomorphic_distinguished _ ((F).map_distinguished T hT) _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e ?_ ?_ ?_
  · simp [T]
  · change (η).app ((F).obj M) ≫ e.hom = 𝟙 ((F).obj M) ≫ (F).map ((η').app M)
    rw [Category.id_comp]
    exact he
  · simp

end QtSelection.Geometry.Cohomology
