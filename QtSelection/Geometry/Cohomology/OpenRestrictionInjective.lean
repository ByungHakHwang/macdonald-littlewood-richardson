import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.Topology.Sheaves.Sheafify

/-!
# Restriction of injective modules along an open immersion

Extension by zero is left adjoint to restriction. Its stalk outside
the open immersion vanishes, and restriction of the extension is
canonically isomorphic to the original sheaf of modules.

The construction follows the extension-by-zero proof of Stacks 01E1
and the corresponding Axiom Stacks formalization of Stacks 00AB.

See [Stacks 01E1](https://stacks.math.columbia.edu/tag/01E1) and
[Axiom Stacks, ModuleExtensionByZero](https://github.com/AxiomMath/Stacks/blob/ea58435651f8d008abd1b5ec5e534e75a56957bb/StacksFrontier/Topology/Sheaves/OpenImmersion/ModuleExtensionByZero.lean)
(Apache-2.0).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace QtSelection.Geometry.Cohomology

universe u

attribute [local implicit_reducible] CategoryTheory.Functor.sheafPushforwardContinuous

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]

private def restrictionRingHom : X.ringCatSheaf ⟶
    (j.opensFunctor.sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj Y.ringCatSheaf :=
  let α : X.presheaf ⟶ j.opensFunctor.op ⋙ Y.presheaf :=
    { app U := (j.appIso U.unop).inv }
  ⟨Functor.whiskerRight α (forget₂ CommRingCat RingCat)⟩

private instance presheafRestriction_isRightAdjoint :
    (PresheafOfModules.pushforward.{u} (F := j.opensFunctor) (R := Y.ringCatSheaf.obj)
      (S := X.ringCatSheaf.obj) (restrictionRingHom j).hom).IsRightAdjoint :=
  PresheafOfModules.instIsRightAdjointPushforward _

private instance restriction_isRightAdjoint :
    (SheafOfModules.pushforward.{u} (restrictionRingHom j)).IsRightAdjoint :=
  SheafOfModules.instIsRightAdjointPushforward _

private abbrev presheafExtension : X.PresheafOfModules ⥤ Y.PresheafOfModules :=
  PresheafOfModules.pullback.{u} (restrictionRingHom j).hom

/-- Extension by zero along an open immersion. -/
def extensionByZero : X.Modules ⥤ Y.Modules := SheafOfModules.pullback.{u} (restrictionRingHom j)

/-- Extension by zero is left adjoint to restriction. -/
def extensionByZeroAdjunction :
    extensionByZero j ⊣ Scheme.Modules.restrictFunctor j :=
  SheafOfModules.pullbackPushforwardAdjunction.{u} (restrictionRingHom j)

/-- Restriction is also a right adjoint, with extension by zero on the left. -/
instance restrictFunctor_isRightAdjoint : (Scheme.Modules.restrictFunctor j).IsRightAdjoint :=
  (extensionByZeroAdjunction j).isRightAdjoint

/-- Open restriction is left exact. -/
instance restrictFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (Scheme.Modules.restrictFunctor j) := inferInstance

/-- Open restriction is right exact. -/
instance restrictFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (Scheme.Modules.restrictFunctor j) := inferInstance

/-- Restriction is additive on morphisms of sheaves of modules. -/
instance restrictFunctor_additive : (Scheme.Modules.restrictFunctor j).Additive :=
  Functor.additive_of_preserves_binary_products _

private theorem isIso_extensionByZeroAdjunction_unit :
    IsIso (extensionByZeroAdjunction j).unit :=
  let adj : Adjunction.Triple (extensionByZero j) (Scheme.Modules.restrictFunctor j)
      (Scheme.Modules.pushforward j) :=
    ⟨extensionByZeroAdjunction j, Scheme.Modules.restrictAdjunction j⟩
  adj.isIso_unit_iff_isIso_counit.mpr inferInstance

private def presheafExtensionFreeYonedaIso (U : X.Opens) :
    (presheafExtension j).obj
      ((PresheafOfModules.free X.ringCatSheaf.obj).obj (yoneda.obj U)) ≅
      (PresheafOfModules.free Y.ringCatSheaf.obj).obj (yoneda.obj (j.opensFunctor.obj U)) := by
  let adj := PresheafOfModules.pullbackPushforwardAdjunction.{u} (restrictionRingHom j).hom
  let M := (PresheafOfModules.free X.ringCatSheaf.obj).obj (yoneda.obj U)
  let F := PresheafOfModules.pushforward.{u} (restrictionRingHom j).hom ⋙ coyoneda.obj (op M)
  let h : F.CorepresentableBy ((presheafExtension j).obj M) :=
    { homEquiv := adj.homEquiv _ _
      homEquiv_comp := fun _ _ ↦ adj.homEquiv_naturality_right _ _ }
  exact h.uniqueUpToIso
    (PresheafOfModules.pushforwardCompCoyonedaFreeYonedaCorepresentableBy
      (restrictionRingHom j).hom U)

private theorem isZero_presheafExtensionFreeYoneda (U : X.Opens) (V : Y.Opens)
    (hV : ¬ V ≤ j.opensFunctor.obj ⊤) :
    IsZero (((presheafExtension j).obj
      ((PresheafOfModules.free X.ringCatSheaf.obj).obj (yoneda.obj U))).obj (op V)) := by
  have h : ¬ V ≤ j.opensFunctor.obj U :=
    fun h ↦ hV (h.trans (j.image_mono le_top))
  have hFree : IsZero (((PresheafOfModules.free Y.ringCatSheaf.obj).obj
      (yoneda.obj (j.opensFunctor.obj U))).obj (op V)) := by
    have : Subsingleton (((PresheafOfModules.free Y.ringCatSheaf.obj).obj
        (yoneda.obj (j.opensFunctor.obj U))).obj (op V)) :=
      ⟨fun _ _ ↦ Finsupp.ext fun i ↦ (h (leOfHom i)).elim⟩
    exact ModuleCat.isZero_of_subsingleton _
  exact hFree.of_iso ((PresheafOfModules.evaluation Y.ringCatSheaf.obj (op V)).mapIso
    (presheafExtensionFreeYonedaIso j U))

private instance presheafExtension_preservesColimits :
    PreservesColimitsOfSize.{u, u} (presheafExtension j) :=
  (PresheafOfModules.pullbackPushforwardAdjunction.{u}
    (restrictionRingHom j).hom).leftAdjoint_preservesColimits

private instance presheafExtension_preservesSmallColimits :
    PreservesColimitsOfSize.{0, 0} (presheafExtension j) :=
  (PresheafOfModules.pullbackPushforwardAdjunction.{u}
    (restrictionRingHom j).hom).leftAdjoint_preservesColimits

private theorem isZero_presheafExtension_colimit {J : Type*} [Category J]
    {F : J ⥤ X.PresheafOfModules} {c : Cocone F} (V : Y.Opens)
    [PreservesColimit F (presheafExtension j ⋙
      PresheafOfModules.evaluation Y.ringCatSheaf.obj (op V))]
    (hc : IsColimit c)
    (h : ∀ i, IsZero (((presheafExtension j).obj (F.obj i)).obj (op V))) :
    IsZero (((presheafExtension j).obj c.pt).obj (op V)) :=
  IsColimit.isZero_pt (isColimitOfPreserves
    (presheafExtension j ⋙ PresheafOfModules.evaluation Y.ringCatSheaf.obj (op V)) hc)
    (Functor.isZero _ h)

private theorem isZero_presheafExtension (M : X.PresheafOfModules) (V : Y.Opens)
    (hV : ¬ V ≤ j.opensFunctor.obj ⊤) :
    IsZero (((presheafExtension j).obj M).obj (op V)) := by
  apply isZero_presheafExtension_colimit j V M.isColimitFreeYonedaCoproductsCokernelCofork
  intro i
  cases i <;>
    exact isZero_presheafExtension_colimit j V (colimit.isColimit _) fun m ↦
      isZero_presheafExtensionFreeYoneda j m.as.obj.unop V hV

private theorem isZero_presheafExtensionStalk (M : X.PresheafOfModules) (x : Y)
    (hx : x ∉ j.opensFunctor.obj ⊤) :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj
      ((presheafExtension j).obj M).presheaf) := by
  refine IsColimit.isZero_pt (colimit.isColimit _) (Functor.isZero _ fun V ↦ ?_)
  exact @AddCommGrpCat.isZero_of_subsingleton _
    (ModuleCat.isZero_iff_subsingleton.mp
      (isZero_presheafExtension j M V.unop.val fun h ↦ hx (h V.unop.property)))

private def extensionByZeroUnderlyingIso (M : X.Modules) :
    (Scheme.Modules.toPresheaf Y).obj ((extensionByZero j).obj M) ≅
      (presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u} ⋙
        sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).obj
          ((presheafExtension j).obj M.val).presheaf :=
  (Scheme.Modules.toPresheaf Y).mapIso ((SheafOfModules.pullbackIso
    (restrictionRingHom j)).app M) ≪≫
    (PresheafOfModules.sheafificationCompForgetCompToPresheaf
      (𝟙 Y.ringCatSheaf.obj)).app ((presheafExtension j).obj M.val)

/-- The stalk of the extension by zero outside the given open is zero. -/
theorem isZero_extensionByZero_stalk (M : X.Modules) (x : Y) (hx : x ∉ j.opensFunctor.obj ⊤) :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj
      ((Scheme.Modules.toPresheaf Y).obj ((extensionByZero j).obj M))) := by
  let P := ((presheafExtension j).obj M.val).presheaf
  let F := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have : IsIso (F.map (toSheafify (Opens.grothendieckTopology Y) P)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P
  exact ((isZero_presheafExtensionStalk j M.val x hx).of_iso
    (asIso (F.map (toSheafify (Opens.grothendieckTopology Y) P))).symm).of_iso
    (F.mapIso (extensionByZeroUnderlyingIso j M))

private theorem mono_stalkMap {M N : X.Modules} (f : M ⟶ N) [Mono f] (x : X) :
    Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((Scheme.Modules.toPresheaf X).map f)) := by
  have hm : Mono ((Scheme.Modules.toPresheaf X).map f) := Functor.map_mono _ f
  apply ConcreteCategory.mono_of_injective
  apply TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective
  intro U
  exact (ConcreteCategory.mono_iff_injective_of_preservesPullback _).mp
    ((NatTrans.mono_iff_mono_app _).mp hm (op U))

private theorem mono_extensionByZero_stalkMap {M N : X.Modules} (f : M ⟶ N) [Mono f] (y : Y) :
    Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
      ((Scheme.Modules.toPresheaf Y).map ((extensionByZero j).map f))) := by
  by_cases hy : y ∈ j.opensFunctor.obj ⊤
  · obtain ⟨x, _, rfl⟩ := hy
    have := isIso_extensionByZeroAdjunction_unit j
    let E := extensionByZero j
    let R := Scheme.Modules.restrictFunctor j
    let η := (extensionByZeroAdjunction j).unit
    have hm : Mono (R.map (E.map f)) := by
      have e : Arrow.mk f ≅ Arrow.mk (R.map (E.map f)) :=
        Arrow.isoMk (asIso (η.app M)) (asIso (η.app N)) (η.naturality f).symm
      exact ((MorphismProperty.monomorphisms X.Modules).arrow_mk_iso_iff e).mp ‹Mono f›
    let α := Scheme.Modules.restrictStalkNatIso j x
    have e : Arrow.mk ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((Scheme.Modules.toPresheaf X).map (R.map (E.map f)))) ≅
        Arrow.mk ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (j x)).map
          ((Scheme.Modules.toPresheaf Y).map (E.map f))) :=
      Arrow.isoMk (α.app (E.obj M)) (α.app (E.obj N)) (α.hom.naturality (E.map f)).symm
    exact ((MorphismProperty.monomorphisms AddCommGrpCat.{u}).arrow_mk_iso_iff e).mp
      (mono_stalkMap (R.map (E.map f)) x)
  · exact ⟨fun g h _ ↦ (isZero_extensionByZero_stalk j M y hy).eq_of_tgt g h⟩

/-- Extension by zero preserves monomorphisms. -/
instance extensionByZero_preservesMonomorphisms : (extensionByZero j).PreservesMonomorphisms where
  preserves {M N} f _ := by
    let F := SheafOfModules.toSheaf.{u} Y.ringCatSheaf
    have h : ∀ y : Y, Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
      (F.map ((extensionByZero j).map f)).hom) := mono_extensionByZero_stalkMap j f
    exact F.mono_of_mono_map (TopCat.Presheaf.mono_of_stalk_mono (F.map ((extensionByZero j).map f)))

/-- Restriction along an open immersion preserves injective modules (Stacks 01E1). -/
instance restrictFunctor_preservesInjectiveObjects :
    (Scheme.Modules.restrictFunctor j).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (extensionByZeroAdjunction j)

end QtSelection.Geometry.Cohomology
