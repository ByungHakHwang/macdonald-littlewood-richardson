import QtSelection.Geometry.Canonical.SchemeModuleDualHom

/-!
# Restriction of internal Hom along an open immersion
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite PresheafOfModules

namespace QtSelection.Geometry.Canonical

universe u

variable {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M N : X.Modules)

private abbrev SectionHom (U : X.Opens) := Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U)

set_option backward.isDefEq.respectTransparency false in
private def restrictInternalHomFamily (V : Y.Opens)
    (φ : Γ(schemeModuleInternalHom M N, j ''ᵁ V)) :
    Γ(schemeModuleInternalHom (M.restrict j) (N.restrict j), V) :=
  ⟨fun W f ↦ ((ModuleCat.restrictScalars (j.appIso W.unop).inv.hom).map
    (ModuleCat.ofHom (φ.1 (j.opensFunctor.op.map f)))).hom, by
    intro U W f g x
    change N.val.map (j.opensFunctor.op.map g) (φ.1 (j.opensFunctor.op.map f) x) =
      φ.1 (j.opensFunctor.op.map (f ≫ g)) (M.val.map (j.opensFunctor.op.map g) x)
    exact (φ.2 (j.opensFunctor.op.map f) (j.opensFunctor.op.map g) x).trans
      (InternalHom.congr_app φ (j.opensFunctor.op.map_comp f g).symm _)⟩

set_option backward.isDefEq.respectTransparency false in
private def restrictInternalHomFamilyLinear (V : Y.Opens) :
    Γ((schemeModuleInternalHom M N).restrict j, V) →ₗ[Γ(Y, V)]
      Γ(schemeModuleInternalHom (M.restrict j) (N.restrict j), V) where
  toFun := restrictInternalHomFamily j M N V
  map_add' φ ψ := by
    apply InternalHom.naturalFamilies_ext
    intro W f x
    rfl
  map_smul' r φ := by
    apply InternalHom.naturalFamilies_ext
    intro W f x
    change X.presheaf.map (j.opensFunctor.op.map f) ((j.appIso V).inv r) •
        φ.1 (j.opensFunctor.op.map f) x =
      (j.appIso W.unop).inv (Y.presheaf.map f r) • φ.1 (j.opensFunctor.op.map f) x
    exact congrArg (fun t : Γ(X, j ''ᵁ W.unop) ↦ t • φ.1 (j.opensFunctor.op.map f) x)
      (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (j.appIso_inv_naturality f).symm) r)

set_option backward.isDefEq.respectTransparency false in
/-- The restriction map on internal Hom, using the same local maps on the
image of every subopen. -/
def schemeModuleInternalHomRestrictMap :
    (schemeModuleInternalHom M N).restrict j ⟶ schemeModuleInternalHom (M.restrict j) (N.restrict j) :=
  ⟨{
    app V := by
      let c := ModuleCat.ofHom (restrictInternalHomFamilyLinear j M N V.unop)
      exact c
    naturality {V W} f := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro φ
      apply InternalHom.naturalFamilies_ext
      intro U g x
      change φ.1 (j.opensFunctor.op.map f ≫ j.opensFunctor.op.map g) x =
        φ.1 (j.opensFunctor.op.map (f ≫ g)) x
      exact InternalHom.congr_app φ (j.opensFunctor.op.map_comp f g).symm x }⟩

@[simp] theorem schemeModuleInternalHomRestrictMap_apply (V : Y.Opens)
    (φ : Γ((schemeModuleInternalHom M N).restrict j, V)) {W : Y.Opens}
    (f : op V ⟶ op W) (x : Γ(M.restrict j, W)) :
    ((schemeModuleInternalHomRestrictMap j M N).app V φ).1 f x =
      φ.1 (j.opensFunctor.op.map f) x := rfl

private theorem imagePreimage_eq_of_le_image {V : Y.Opens} {W : X.Opens} (h : W ≤ j ''ᵁ V) :
    j ''ᵁ j ⁻¹ᵁ W = W :=
  (j.image_preimage_eq_opensRange_inf W).trans (inf_eq_right.mpr (h.trans (j.image_le_opensRange V)))

set_option backward.isDefEq.respectTransparency false in
private theorem restrictInternalHomFamily_injective (V : Y.Opens) :
    Function.Injective (restrictInternalHomFamily j M N V) := by
  intro φ ψ h
  apply InternalHom.naturalFamilies_ext
  intro W f x
  let P (T : X.Opens) : Prop := ∀ (g : op (j ''ᵁ V) ⟶ op T) (m : Γ(M, T)), φ.1 g m = ψ.1 g m
  let U := j ⁻¹ᵁ W.unop
  have hWU : W.unop ≤ j ''ᵁ V := leOfHom f.unop
  have hUV : U ≤ V := by
    simpa only [j.preimage_image_eq] using j.preimage_mono hWU
  have hP : P (j ''ᵁ U) := by
    intro g m
    let k : op V ⟶ op U := (homOfLE hUV).op
    have hg : g = j.opensFunctor.op.map k := Subsingleton.elim _ _
    subst g
    exact congrArg (fun s : Γ(schemeModuleInternalHom (M.restrict j) (N.restrict j), V) ↦ s.1 k m) h
  exact (show P W.unop from imagePreimage_eq_of_le_image j hWU ▸ hP) f x

set_option backward.isDefEq.respectTransparency false in
private def unrestrictInternalHomComponent {V W : Y.Opens}
    (φ : Γ(schemeModuleInternalHom (M.restrict j) (N.restrict j), V)) (f : op V ⟶ op W) :
    SectionHom M N (j ''ᵁ W) := by
  let e := (j.appIso W).symm.commRingCatIsoToRingEquiv
  let T := ModuleCat.restrictScalars e.toRingHom
  let m := ModuleCat.ofHom (φ.1 f)
  exact (T.preimage m).hom

set_option backward.isDefEq.respectTransparency false in
private theorem unrestrictInternalHomComponent_apply {V W : Y.Opens}
    (φ : Γ(schemeModuleInternalHom (M.restrict j) (N.restrict j), V)) (f : op V ⟶ op W)
    (x : Γ(M, j ''ᵁ W)) : unrestrictInternalHomComponent j M N φ f x = φ.1 f x := by
  let e := (j.appIso W).symm.commRingCatIsoToRingEquiv
  let T := ModuleCat.restrictScalars e.toRingHom
  let m := ModuleCat.ofHom (φ.1 f)
  exact congrArg (fun g : T.obj (M.val.obj (op (j ''ᵁ W))) ⟶ T.obj (N.val.obj (op (j ''ᵁ W))) ↦ g x)
    (T.map_preimage m)

private theorem preimage_le_of_le_image {V : Y.Opens} {W : X.Opens} (h : W ≤ j ''ᵁ V) :
    j ⁻¹ᵁ W ≤ V := by
  simpa only [j.preimage_image_eq] using j.preimage_mono h

set_option backward.isDefEq.respectTransparency false in
private def unrestrictInternalHomAt {V : Y.Opens}
    (φ : Γ(schemeModuleInternalHom (M.restrict j) (N.restrict j), V)) {W : X.Opens}
    (f : op (j ''ᵁ V) ⟶ op W) : SectionHom M N W :=
  cast (congrArg (SectionHom M N) (imagePreimage_eq_of_le_image j (leOfHom f.unop)))
    (unrestrictInternalHomComponent j M N φ (homOfLE (preimage_le_of_le_image j (leOfHom f.unop))).op)

set_option backward.isDefEq.respectTransparency false in
private theorem unrestrictInternalHomAt_natural {V : Y.Opens}
    (φ : Γ(schemeModuleInternalHom (M.restrict j) (N.restrict j), V)) {U W : X.Opens}
    (f : op (j ''ᵁ V) ⟶ op U) (g : op U ⟶ op W) (x : Γ(M, U)) :
    N.val.map g (unrestrictInternalHomAt j M N φ f x) =
      unrestrictInternalHomAt j M N φ (f ≫ g) (M.val.map g x) := by
  let U' := j ⁻¹ᵁ U
  let W' := j ⁻¹ᵁ W
  let a : op V ⟶ op U' := (homOfLE (preimage_le_of_le_image j (leOfHom f.unop))).op
  let b : op V ⟶ op W' := (homOfLE (preimage_le_of_le_image j (leOfHom (f ≫ g).unop))).op
  let g' : op U' ⟶ op W' := (homOfLE (j.preimage_mono (leOfHom g.unop))).op
  have transport (P Q : X.Opens) (hP : j ''ᵁ U' = P) (hQ : j ''ᵁ W' = Q)
      (i : op P ⟶ op Q) (m : Γ(M, P)) :
      N.val.map i ((cast (congrArg (SectionHom M N) hP)
          (unrestrictInternalHomComponent j M N φ a)) m) =
        (cast (congrArg (SectionHom M N) hQ)
          (unrestrictInternalHomComponent j M N φ b)) (M.val.map i m) := by
    subst P
    subst Q
    have hi : i = j.opensFunctor.op.map g' := Subsingleton.elim _ _
    subst i
    change N.val.map (j.opensFunctor.op.map g') (unrestrictInternalHomComponent j M N φ a m) =
      unrestrictInternalHomComponent j M N φ b (M.val.map (j.opensFunctor.op.map g') m)
    rw [unrestrictInternalHomComponent_apply, unrestrictInternalHomComponent_apply]
    exact (φ.2 a g' m).trans (InternalHom.congr_app φ (Subsingleton.elim _ _) _)
  exact transport U W (imagePreimage_eq_of_le_image j (leOfHom f.unop))
    (imagePreimage_eq_of_le_image j (leOfHom (f ≫ g).unop)) g x

set_option backward.isDefEq.respectTransparency false in
private theorem restrictInternalHomFamily_surjective (V : Y.Opens) :
    Function.Surjective (restrictInternalHomFamily j M N V) := by
  intro φ
  refine ⟨⟨fun _ f ↦ unrestrictInternalHomAt j M N φ f,
    fun _ _ f g x ↦ unrestrictInternalHomAt_natural j M N φ f g x⟩, ?_⟩
  apply InternalHom.naturalFamilies_ext
  intro W f x
  let W' := j ⁻¹ᵁ (j ''ᵁ W.unop)
  have transport (Z : Y.Opens) (hZ : Z = W.unop) (h : j ''ᵁ Z = j ''ᵁ W.unop)
      (g : op V ⟶ op Z) :
      (cast (congrArg (SectionHom M N) h) (unrestrictInternalHomComponent j M N φ g)) x = φ.1 f x := by
    subst Z
    have hg : g = f := Subsingleton.elim _ _
    subst g
    cases (Subsingleton.elim h rfl)
    exact unrestrictInternalHomComponent_apply j M N φ f x
  let k := j.opensFunctor.op.map f
  exact transport W' (j.preimage_image_eq W.unop) (imagePreimage_eq_of_le_image j (leOfHom k.unop))
    (homOfLE (preimage_le_of_le_image j (leOfHom k.unop))).op

set_option backward.isDefEq.respectTransparency false in
/-- Internal Hom commutes with restriction to any open immersion. -/
def schemeModuleInternalHomRestrictIso :
    (schemeModuleInternalHom M N).restrict j ≅ schemeModuleInternalHom (M.restrict j) (N.restrict j) := by
  let f := schemeModuleInternalHomRestrictMap j M N
  have : IsIso f := by
    apply (Scheme.Modules.Hom.isIso_iff_isIso_app (φ := f)).mpr
    intro V
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨restrictInternalHomFamily_injective j M N V, restrictInternalHomFamily_surjective j M N V⟩
  exact asIso f

@[simp] theorem schemeModuleInternalHomRestrictIso_hom :
    (schemeModuleInternalHomRestrictIso j M N).hom = schemeModuleInternalHomRestrictMap j M N := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of internal Hom commutes with precomposition by a
morphism of the source modules. -/
theorem schemeModuleInternalHomRestrictMap_precomp {P : X.Modules} (ψ : P ⟶ M) :
    (Scheme.Modules.restrictFunctor j).map (schemeModuleInternalHomPrecomp (N := N) ψ) ≫
        schemeModuleInternalHomRestrictMap j P N =
      schemeModuleInternalHomRestrictMap j M N ≫
        schemeModuleInternalHomPrecomp ((Scheme.Modules.restrictFunctor j).map ψ) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply InternalHom.naturalFamilies_ext
  intro W f y
  rfl

end QtSelection.Geometry.Canonical
