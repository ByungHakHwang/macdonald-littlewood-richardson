import QtSelection.Geometry.Canonical.BasicOpenSheafComparison

/-!
# Gluing morphisms of sheaves of modules on an open cover
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u v

variable {X : Scheme.{u}} {M N : X.Modules}

set_option backward.isDefEq.respectTransparency false in
/-- View a morphism on an open subscheme as a morphism on the corresponding over site. -/
def moduleMorphismOver (U : X.Opens) (φ : M.restrict U.ι ⟶ N.restrict U.ι) :
    M.over U ⟶ N.over U :=
  (Scheme.Modules.overEquiv U).functor.preimage
    ((Scheme.Modules.overFunctorEquiv U).hom.app M ≫ φ ≫
      (Scheme.Modules.overFunctorEquiv U).inv.app N)

/-- Equal open immersions have equal images of each open. -/
theorem openImmersion_image_congr {U V : Scheme.{u}} {f g : U ⟶ V} [IsOpenImmersion f] [IsOpenImmersion g]
    (h : f = g) (W : U.Opens) : f ''ᵁ W = g ''ᵁ W := by
  subst h
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem moduleMorphismOver_injective (U : X.Opens) :
    Function.Injective (moduleMorphismOver (M := M) (N := N) U) := by
  intro φ ψ heq
  have h := congrArg ((Scheme.Modules.overEquiv U).functor.map) heq
  rw [moduleMorphismOver, moduleMorphismOver, Functor.map_preimage, Functor.map_preimage] at h
  exact (cancel_mono ((Scheme.Modules.overFunctorEquiv U).inv.app N)).mp
    ((cancel_epi ((Scheme.Modules.overFunctorEquiv U).hom.app M)).mp h)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem moduleMorphismOver_restrict (U : X.Opens) (φ : M ⟶ N) :
    moduleMorphismOver U ((Scheme.Modules.restrictFunctor U.ι).map φ) = φ.over U := by
  apply (Scheme.Modules.overEquiv U).functor.map_injective
  rw [moduleMorphismOver, Functor.map_preimage, ← Category.assoc,
    ← (Scheme.Modules.overFunctorEquiv U).hom.naturality]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The component at a subopen, with its original section ring as scalars. -/
def moduleMorphismOverOnOpen (U : X.Opens) (φ : M.over U ⟶ N.over U)
    {W : X.Opens} (h : W ≤ U) : M.val.obj (op W) ⟶ N.val.obj (op W) :=
  φ.val.app (op (Over.mk (homOfLE h)))

/-- Evaluate a morphism on an open subscheme on any subopen of the ambient scheme. -/
def moduleMorphismOnOpen (U : X.Opens) (φ : M.restrict U.ι ⟶ N.restrict U.ι)
    {W : X.Opens} (h : W ≤ U) : M.val.obj (op W) ⟶ N.val.obj (op W) :=
  moduleMorphismOverOnOpen U (moduleMorphismOver U φ) h

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the local morphism on an open of the subscheme agrees with
evaluating its coefficient-linear component on the image open. -/
theorem moduleMorphismOnOpen_image (U : X.Opens) (V : (U : Scheme.{u}).Opens)
    (φ : M.restrict U.ι ⟶ N.restrict U.ι) (h : U.ι ''ᵁ V ≤ U)
    (x : M.val.obj (op (U.ι ''ᵁ V))) :
    moduleMorphismOnOpen U φ h x = φ.val.app (op V) x := by
  have e : (Scheme.Modules.overEquiv U).functor.map (moduleMorphismOver U φ) =
      (Scheme.Modules.overFunctorEquiv U).hom.app M ≫ φ ≫
        (Scheme.Modules.overFunctorEquiv U).inv.app N := by
    rw [moduleMorphismOver, Functor.map_preimage]
  have h' := congrArg (fun ψ ↦ ψ.val.app (op V)) e
  exact ConcreteCategory.congr_hom h' x

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem moduleMorphismOverOnOpen_restrict (U : X.Opens) (φ : M ⟶ N)
    {W : X.Opens} (h : W ≤ U) (x : M.val.obj (op W)) :
    moduleMorphismOverOnOpen U (φ.over U) h x = φ.val.app (op W) x := rfl

@[simp] theorem moduleMorphismOnOpen_restrict (U : X.Opens) (φ : M ⟶ N)
    {W : X.Opens} (h : W ≤ U) (x : M.val.obj (op W)) :
    moduleMorphismOnOpen U ((Scheme.Modules.restrictFunctor U.ι).map φ) h x =
      φ.val.app (op W) x := by
  rw [moduleMorphismOnOpen, moduleMorphismOver_restrict, moduleMorphismOverOnOpen_restrict]

set_option backward.isDefEq.respectTransparency false in
private theorem moduleMorphismOverOnOpen_naturality (U : X.Opens) (φ : M.over U ⟶ N.over U)
    {V W : X.Opens} (hVW : V ≤ W) (hW : W ≤ U) (x : M.val.obj (op W)) :
    moduleMorphismOverOnOpen U φ (hVW.trans hW) (M.val.map (homOfLE hVW).op x) =
      N.val.map (homOfLE hVW).op (moduleMorphismOverOnOpen U φ hW x) := by
  let g : Over.mk (homOfLE (hVW.trans hW)) ⟶ Over.mk (homOfLE hW) := Over.homMk (homOfLE hVW)
  exact PresheafOfModules.naturality_apply φ.val g.op x

set_option backward.isDefEq.respectTransparency false in
/-- Restrict a morphism on one over site to a smaller open. -/
def moduleMorphismOverRestrict (U V : X.Opens) (h : V ≤ U) (φ : M.over U ⟶ N.over U) :
    M.over V ⟶ N.over V :=
  (SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE h)).inv.app M ≫
    (SheafOfModules.overMap X.ringCatSheaf (homOfLE h)).map φ ≫
    (SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE h)).hom.app N

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem moduleMorphismOverRestrict_apply (U V : X.Opens) (h : V ≤ U)
    (φ : M.over U ⟶ N.over U) {W : X.Opens} (hW : W ≤ V) (x : M.val.obj (op W)) :
    moduleMorphismOverOnOpen V (moduleMorphismOverRestrict U V h φ) hW x =
      moduleMorphismOverOnOpen U φ (hW.trans h) x := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Comparing the two local morphisms on the pairwise intersection suffices
for comparison on every subopen of that intersection. -/
theorem moduleMorphismOnOpen_compatible_of_over {U V : X.Opens}
    (φ : M.restrict U.ι ⟶ N.restrict U.ι) (ψ : M.restrict V.ι ⟶ N.restrict V.ι)
    (h : moduleMorphismOverRestrict U (U ⊓ V) inf_le_left (moduleMorphismOver U φ) =
      moduleMorphismOverRestrict V (U ⊓ V) inf_le_right (moduleMorphismOver V ψ))
    {W : X.Opens} (hU : W ≤ U) (hV : W ≤ V) (x : M.val.obj (op W)) :
    moduleMorphismOnOpen U φ hU x = moduleMorphismOnOpen V ψ hV x := by
  have hW : W ≤ U ⊓ V := le_inf hU hV
  exact (moduleMorphismOverRestrict_apply U (U ⊓ V) inf_le_left _ hW x).symm.trans
    ((congrArg (fun t ↦ moduleMorphismOverOnOpen (U ⊓ V) t hW x) h).trans
      (moduleMorphismOverRestrict_apply V (U ⊓ V) inf_le_right _ hW x))

variable {ι : Type v} (U : ι → X.Opens) (hcover : (⨆ i, U i) = ⊤)

private def CoverBasis : Type u := {W : X.Opens // ∃ i, W ≤ U i}

include hcover in
theorem coverBasis_isBasis : Opens.IsBasis (Set.range (Subtype.val : CoverBasis U → X.Opens)) := by
  rw [Opens.isBasis_iff_nbhd]
  intro W x hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover.symm ▸ Opens.mem_top x)
  exact ⟨W ⊓ U i, ⟨⟨W ⊓ U i, i, inf_le_right⟩, rfl⟩, ⟨hx, hi⟩, inf_le_left⟩

section Over

variable (φ : ∀ i, M.over (U i) ⟶ N.over (U i))
  (hφ : ∀ i j ⦃W : X.Opens⦄ (hi : W ≤ U i) (hj : W ≤ U j) (x : M.val.obj (op W)),
    moduleMorphismOverOnOpen (U i) (φ i) hi x = moduleMorphismOverOnOpen (U j) (φ j) hj x)

private def coverBasisComponent (W : CoverBasis U) :
    M.val.obj (op W.val) ⟶ N.val.obj (op W.val) :=
  moduleMorphismOverOnOpen (U W.property.choose) (φ W.property.choose) W.property.choose_spec

set_option backward.isDefEq.respectTransparency false in
include hφ in
private theorem coverBasisComponent_eq (W : CoverBasis U) (i : ι) (hi : W.val ≤ U i)
    (x : M.val.obj (op W.val)) :
    coverBasisComponent U φ W x = moduleMorphismOverOnOpen (U i) (φ i) hi x := by
  exact hφ _ i _ hi x

set_option backward.isDefEq.respectTransparency false in
include hφ in
private def coverBasisComparison :
    (inducedFunctor (Subtype.val : CoverBasis U → X.Opens)).op ⋙ M.presheaf ⟶
      (inducedFunctor (Subtype.val : CoverBasis U → X.Opens)).op ⋙ N.presheaf where
  app W := (forget₂ _ Ab).map (coverBasisComponent U φ W.unop)
  naturality V W f := by
    ext x
    let g := (inducedFunctor (Subtype.val : CoverBasis U → X.Opens)).map f.unop
    let h := leOfHom g
    let i := V.unop.property.choose
    have hi : V.unop.val ≤ U i := V.unop.property.choose_spec
    change coverBasisComponent U φ W.unop (M.val.map g.op x) =
      N.val.map g.op (coverBasisComponent U φ V.unop x)
    rw [coverBasisComponent_eq U φ hφ W.unop i (h.trans hi),
      coverBasisComponent_eq U φ hφ V.unop i hi]
    exact moduleMorphismOverOnOpen_naturality (U i) (φ i) h hi x

set_option backward.isDefEq.respectTransparency false in
/-- Glue compatible module morphisms on the over sites of an open cover. -/
def moduleMorphismGluingOver : M ⟶ N :=
  ⟨presheafModuleHomOfBasis (Subtype.val : CoverBasis U → X.Opens) (coverBasis_isBasis U hcover)
    M.val N (coverBasisComparison U φ hφ) (fun W a x ↦ (coverBasisComponent U φ W).hom.map_smul a x)⟩

set_option backward.isDefEq.respectTransparency false in
theorem moduleMorphismGluingOver_apply (i : ι) {W : X.Opens} (hi : W ≤ U i)
    (x : M.val.obj (op W)) :
    (moduleMorphismGluingOver U hcover φ hφ).val.app (op W) x =
      moduleMorphismOverOnOpen (U i) (φ i) hi x := by
  let W' : CoverBasis U := ⟨W, i, hi⟩
  have e := presheafModuleHomOfBasis_app (Subtype.val : CoverBasis U → X.Opens)
    (coverBasis_isBasis U hcover) M.val N (coverBasisComparison U φ hφ)
    (fun W a x ↦ (coverBasisComponent U φ W).hom.map_smul a x) W' x
  exact e.trans (coverBasisComponent_eq U φ hφ W' i hi x)

set_option backward.isDefEq.respectTransparency false in
theorem moduleMorphismGluingOver_over (i : ι) :
    (moduleMorphismGluingOver U hcover φ hφ).over (U i) = φ i := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  ext x
  exact moduleMorphismGluingOver_apply U hcover φ hφ i (leOfHom V.unop.hom) x

end Over

variable (φ : ∀ i, M.restrict (U i).ι ⟶ N.restrict (U i).ι)
  (hφ : ∀ i j ⦃W : X.Opens⦄ (hi : W ≤ U i) (hj : W ≤ U j) (x : M.val.obj (op W)),
    moduleMorphismOnOpen (U i) (φ i) hi x = moduleMorphismOnOpen (U j) (φ j) hj x)

/-- Glue compatible local morphisms on the open subschemes of a cover. -/
def moduleMorphismGluing : M ⟶ N :=
  moduleMorphismGluingOver U hcover (fun i ↦ moduleMorphismOver (U i) (φ i)) hφ

theorem moduleMorphismGluing_apply (i : ι) {W : X.Opens} (hi : W ≤ U i)
    (x : M.val.obj (op W)) :
    (moduleMorphismGluing U hcover φ hφ).val.app (op W) x = moduleMorphismOnOpen (U i) (φ i) hi x :=
  moduleMorphismGluingOver_apply U hcover _ hφ i hi x

set_option backward.isDefEq.respectTransparency false in
theorem moduleMorphismGluing_restrict (i : ι) :
    (Scheme.Modules.restrictFunctor (U i).ι).map (moduleMorphismGluing U hcover φ hφ) = φ i := by
  apply moduleMorphismOver_injective
  rw [moduleMorphismOver_restrict]
  exact moduleMorphismGluingOver_over U hcover _ hφ i

set_option backward.isDefEq.respectTransparency false in
include hcover in
/-- Two morphisms agreeing after restriction to an open cover are equal. -/
theorem moduleMorphism_ext_restrictCover {α β : M ⟶ N}
    (h : ∀ i, (Scheme.Modules.restrictFunctor (U i).ι).map α =
      (Scheme.Modules.restrictFunctor (U i).ι).map β) : α = β := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  ext s
  apply TopCat.Presheaf.IsSheaf.section_ext N.isSheaf
  intro x hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover.symm ▸ Opens.mem_top x)
  let V := W.unop ⊓ U i
  let g : W ⟶ op V := (homOfLE inf_le_left).op
  refine ⟨V, inf_le_left, ⟨hx, hi⟩, ?_⟩
  change N.val.map g (α.val.app W s) = N.val.map g (β.val.app W s)
  rw [← PresheafOfModules.naturality_apply α.val g, ← PresheafOfModules.naturality_apply β.val g,
    ← moduleMorphismOnOpen_restrict (U i) α (inf_le_right : V ≤ U i),
    ← moduleMorphismOnOpen_restrict (U i) β (inf_le_right : V ≤ U i), h i]

set_option backward.isDefEq.respectTransparency false in
theorem moduleMorphismOnOpen_bijective (V : X.Opens) (α : M.restrict V.ι ⟶ N.restrict V.ι)
    [IsIso α] {W : X.Opens} (hW : W ≤ V) : Function.Bijective (moduleMorphismOnOpen V α hW) := by
  have : IsIso ((Scheme.Modules.overEquiv V).functor.map (moduleMorphismOver V α)) := by
    rw [moduleMorphismOver, Functor.map_preimage]
    infer_instance
  have := isIso_of_reflects_iso (moduleMorphismOver V α) (Scheme.Modules.overEquiv V).functor
  let E := SheafOfModules.evaluation (X.ringCatSheaf.over V) (op (Over.mk (homOfLE hW)))
  exact ConcreteCategory.bijective_of_isIso (E.map (moduleMorphismOver V α))

set_option backward.isDefEq.respectTransparency false in
include hcover in
/-- A module morphism is invertible if its restrictions to an open cover are invertible. -/
theorem moduleMorphism_isIso_of_restrictCover (α : M ⟶ N)
    (h : ∀ i, IsIso ((Scheme.Modules.restrictFunctor (U i).ι).map α)) : IsIso α := by
  let F := (SheafOfModules.toSheaf X.ringCatSheaf).map α
  let J := Opens.grothendieckTopology X
  have hb (i : ι) {W : X.Opens} (hW : W ≤ U i) : Function.Bijective (F.hom.app (op W)) := by
    let _ := h i
    have heq : (F.hom.app (op W) : M.val.obj (op W) → N.val.obj (op W)) =
        moduleMorphismOnOpen (U i) ((Scheme.Modules.restrictFunctor (U i).ι).map α) hW := by
      funext x
      exact (moduleMorphismOnOpen_restrict _ _ hW x).symm
    rw [heq]
    exact moduleMorphismOnOpen_bijective _ _ hW
  have : Presheaf.IsLocallyInjective J F.hom := by
    constructor
    intro W x y hxy z hz
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover.symm ▸ Opens.mem_top z)
    let V := W.unop ⊓ U i
    let g : W ⟶ op V := (homOfLE inf_le_left).op
    refine ⟨V, homOfLE inf_le_left, ?_, ⟨hz, hi⟩⟩
    apply (hb i (inf_le_right : V ≤ U i)).injective
    exact (congr($(F.hom.naturality g).hom x)).trans
      ((congrArg (fun t ↦ N.presheaf.map g t) hxy).trans (congr($(F.hom.naturality g).hom y)).symm)
  have : Presheaf.IsLocallySurjective J F.hom := by
    apply (TopCat.Presheaf.isLocallySurjective_iff F.hom).mpr
    intro W y z hz
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover.symm ▸ Opens.mem_top z)
    exact ⟨W ⊓ U i, inf_le_left, (hb i inf_le_right).surjective _, ⟨hz, hi⟩⟩
  have : IsIso F := (CategoryTheory.Sheaf.isLocallyBijective_iff_isIso F).mp ⟨‹_›, ‹_›⟩
  have : (SheafOfModules.toSheaf X.ringCatSheaf ⋙ sheafToPresheaf J Ab).ReflectsIsomorphisms :=
    inferInstanceAs (SheafOfModules.forget X.ringCatSheaf ⋙
      PresheafOfModules.toPresheaf X.ringCatSheaf.obj).ReflectsIsomorphisms
  have := reflectsIsomorphisms_of_comp (SheafOfModules.toSheaf X.ringCatSheaf) (sheafToPresheaf J Ab)
  exact isIso_of_reflects_iso α (SheafOfModules.toSheaf X.ringCatSheaf)

set_option backward.isDefEq.respectTransparency false in
/-- The gluing of compatible local isomorphisms is an isomorphism. -/
def moduleIsoGluing (e : ∀ i, M.restrict (U i).ι ≅ N.restrict (U i).ι)
    (he : ∀ i j ⦃W : X.Opens⦄ (hi : W ≤ U i) (hj : W ≤ U j) (x : M.val.obj (op W)),
      moduleMorphismOnOpen (U i) (e i).hom hi x = moduleMorphismOnOpen (U j) (e j).hom hj x) :
    M ≅ N := by
  let α := moduleMorphismGluing U hcover (fun i ↦ (e i).hom) he
  haveI : IsIso α := moduleMorphism_isIso_of_restrictCover U hcover α (fun i ↦ by
    rw [show (Scheme.Modules.restrictFunctor (U i).ι).map α = (e i).hom from
      moduleMorphismGluing_restrict U hcover _ he i]
    infer_instance)
  exact asIso α

set_option backward.isDefEq.respectTransparency false in
theorem moduleIsoGluing_restrict (e : ∀ i, M.restrict (U i).ι ≅ N.restrict (U i).ι)
    (he : ∀ i j ⦃W : X.Opens⦄ (hi : W ≤ U i) (hj : W ≤ U j) (x : M.val.obj (op W)),
      moduleMorphismOnOpen (U i) (e i).hom hi x = moduleMorphismOnOpen (U j) (e j).hom hj x) (i : ι) :
    (Scheme.Modules.restrictFunctor (U i).ι).mapIso (moduleIsoGluing U hcover e he) = e i := by
  apply Iso.ext
  exact moduleMorphismGluing_restrict U hcover (fun i ↦ (e i).hom) he i

end QtSelection.Geometry.Canonical
