import QtSelection.Geometry.Canonical.RelativeExteriorAffine

/-!
# Evaluation of affine sheafification comparisons
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism obtained by a basis comparison retains the given
morphism on the original presheaf. -/
theorem sheafificationIsoOfBasis_hom_toSheafify {X : Scheme.{u}} {ι : Type*}
    (B : ι → X.Opens) (hB : Opens.IsBasis (Set.range B))
    (P : X.PresheafOfModules) (N : X.Modules) (φ : P ⟶ N.val)
    (hφ : ∀ i : ι, Function.Bijective (φ.app (op (B i)))) :
    CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf ≫
      (Scheme.Modules.toPresheaf X).map (sheafificationIsoOfBasis B hB P N φ hφ).hom =
        (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map φ := by
  let g := (sheafificationIsoOfBasis B hB P N φ hφ).hom
  have hg : g = (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm φ := rfl
  have h := PresheafOfModules.toPresheaf_map_sheafificationHomEquiv_def (𝟙 X.ringCatSheaf.obj) g
  rw [hg, Equiv.apply_symm_apply] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- The comparison for open restriction carries the sheafification unit to
the restriction of the original sheafification unit. -/
theorem schemePresheafRestrictSheafificationIso_hom_toSheafify
    {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] (P : Y.PresheafOfModules) :
    CategoryTheory.toSheafify (Opens.grothendieckTopology X) ((schemePresheafRestrict j).obj P).presheaf ≫
      (Scheme.Modules.toPresheaf X).map (schemePresheafRestrictSheafificationIso j P).hom =
    Functor.whiskerLeft j.opensFunctor.op (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) P.presheaf) := by
  have h := (PresheafOfModules.toPresheaf_map_sheafificationHomEquiv_def
    (𝟙 X.ringCatSheaf.obj) (schemePresheafRestrictSheafificationHom j P)).symm
  rw [schemePresheafRestrictSheafificationHom, Equiv.apply_symm_apply] at h
  change _ = Functor.whiskerLeft j.opensFunctor.op
    ((PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).map
      ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app P)) at h
  rw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The exterior cotangent comparison under an open immersion agrees on
the original exterior forms with the sectionwise restriction comparison. -/
theorem relativeExteriorCotangentSheafRestrictIso_hom_toSheafify
    (S : Type u) [CommRing S] {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (f : Y ⟶ Spec (CommRingCat.of S)) (n : ℕ) :
    CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        (relativeExteriorCotangentPresheaf S (j ≫ f) n).presheaf ≫
        (Scheme.Modules.toPresheaf X).map (relativeExteriorCotangentSheafRestrictIso S j f n).hom =
      (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map
          (relativeExteriorCotangentPresheafRestrictIso S j f n).hom ≫
        Functor.whiskerLeft j.opensFunctor.op (CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
          (relativeExteriorCotangentPresheaf S f n).presheaf) := by
  let P := relativeExteriorCotangentPresheaf S (j ≫ f) n
  let Q := relativeExteriorCotangentPresheaf S f n
  let Q' := (schemePresheafRestrict j).obj Q
  let α : P ⟶ Q' := (relativeExteriorCotangentPresheafRestrictIso S j f n).hom
  let F := PresheafOfModules.toPresheaf X.ringCatSheaf.obj
  let L := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let G := Scheme.Modules.toPresheaf X
  let η (T : X.PresheafOfModules) := CategoryTheory.toSheafify (Opens.grothendieckTopology X) T.presheaf
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  have h := congrArg (fun g ↦ F.map g) (adj.unit.naturality α)
  simp only [Functor.map_comp] at h
  change F.map α ≫ η Q' = η P ≫ G.map (L.map α) at h
  unfold relativeExteriorCotangentSheafRestrictIso
  simp only [Iso.trans_hom, Functor.map_comp, Functor.mapIso_hom, ← Category.assoc]
  change (η P ≫ G.map (L.map α)) ≫ G.map (schemePresheafRestrictSheafificationIso j Q).hom = _
  rw [← h, Category.assoc, schemePresheafRestrictSheafificationIso_hom_toSheafify j Q]

section Affine

open PrimeSpectrum

variable {A : CommRingCat.{u}} (P : (Spec A).PresheafOfModules)
  (h : ∀ r : A, IsLocalizedModule.Away r (specPresheafBasicOpenRestriction P r))

local notation "T₀" => (Functor.obj (specPresheafInModuleCat P) (op ⊤) : ModuleCat A)
local notation "N₀" => tilde T₀

set_option backward.isDefEq.respectTransparency false in
/-- The comparison on a basic open is the unique localization equivalence
commuting with restriction from the full affine open. -/
theorem specPresheafToTilde_basicOpen_apply (r : A) (z : P.obj (op (basicOpen r))) :
    letI := h r
    (specPresheafToTilde P h).app (op (basicOpen r)) z =
      IsLocalizedModule.linearEquiv (.powers r) (specPresheafBasicOpenRestriction P r)
        (tilde.toOpen T₀ (basicOpen r)).hom z := by
  rw [specPresheafToTilde, presheafModuleHomOfBasis_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on a basic open after taking the sheafification unit agrees
with the localization equivalence. -/
theorem specPresheafSheafificationIsoTilde_basicOpen_apply (r : A)
    (z : P.obj (op (basicOpen r))) :
    letI := h r
    (specPresheafSheafificationIsoTilde P h).hom.val.app (op (basicOpen r))
        ((CategoryTheory.toSheafify (Opens.grothendieckTopology (Spec A)) P.presheaf).app
          (op (basicOpen r)) z) =
      IsLocalizedModule.linearEquiv (.powers r) (specPresheafBasicOpenRestriction P r)
        (tilde.toOpen T₀ (basicOpen r)).hom z := by
  let φ := specPresheafToTilde P h
  have hb (s : A) : Function.Bijective (φ.app (op (basicOpen s))) := by
    let := h s
    have hs : (φ.app (op (basicOpen s)) : _ → _) =
        IsLocalizedModule.linearEquiv (.powers s) (specPresheafBasicOpenRestriction P s)
          (tilde.toOpen T₀ (basicOpen s)).hom := funext (specPresheafToTilde_basicOpen_apply P h s)
    rw [hs]
    exact (IsLocalizedModule.linearEquiv (.powers s) (specPresheafBasicOpenRestriction P s)
      (tilde.toOpen T₀ (basicOpen s)).hom).bijective
  have hf := sheafificationIsoOfBasis_hom_toSheafify basicOpen isBasis_basic_opens P N₀ φ hb
  have hz : (specPresheafSheafificationIsoTilde P h).hom.val.app (op (basicOpen r))
      ((CategoryTheory.toSheafify (Opens.grothendieckTopology (Spec A)) P.presheaf).app
        (op (basicOpen r)) z) = φ.app (op (basicOpen r)) z := congr($(hf).app (op (basicOpen r)) z)
  exact hz.trans (specPresheafToTilde_basicOpen_apply P h r z)

set_option backward.isDefEq.respectTransparency false in
/-- The affine comparison takes restrictions of global sections to their
canonical localized representatives. -/
theorem specPresheafSheafificationIsoTilde_basicOpen_restriction (r : A) (z : T₀) :
    (specPresheafSheafificationIsoTilde P h).hom.val.app (op (basicOpen r))
        ((CategoryTheory.toSheafify (Opens.grothendieckTopology (Spec A)) P.presheaf).app
          (op (basicOpen r)) (specPresheafBasicOpenRestriction P r z)) =
      tilde.toOpen T₀ (basicOpen r) z := by
  let := h r
  exact (specPresheafSheafificationIsoTilde_basicOpen_apply P h r _).trans
    (IsLocalizedModule.linearEquiv_apply (.powers r) (specPresheafBasicOpenRestriction P r)
      (tilde.toOpen T₀ (basicOpen r)).hom z)

set_option backward.isDefEq.respectTransparency false in
/-- The restriction formula extends from the basic opens to every open of
the affine spectrum. -/
theorem specPresheafSheafificationIsoTilde_open_restriction (W : (Spec A).Opens) (z : T₀) :
    (specPresheafSheafificationIsoTilde P h).hom.val.app (op W)
        ((CategoryTheory.toSheafify (Opens.grothendieckTopology (Spec A)) P.presheaf).app (op W)
          (P.map (homOfLE (le_top : W ≤ ⊤)).op z)) =
      tilde.toOpen T₀ W z := by
  let F := (N₀).presheaf
  let α := CategoryTheory.toSheafify (Opens.grothendieckTopology (Spec A)) P.presheaf ≫
    (Scheme.Modules.toPresheaf (Spec A)).map (specPresheafSheafificationIsoTilde P h).hom
  let f : op (⊤ : (Spec A).Opens) ⟶ op W := (homOfLE le_top).op
  change α.app (op W) (P.presheaf.map f z) = _
  apply TopCat.Presheaf.IsSheaf.section_ext (N₀).isSheaf
  intro x hx
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hxr, hrW : basicOpen r ≤ W⟩ :=
    isBasis_basic_opens.exists_subset_of_mem_open hx W.isOpen
  let g : op W ⟶ op (basicOpen r) := (homOfLE hrW).op
  refine ⟨basicOpen r, hrW, hxr, ?_⟩
  change F.map g (α.app (op W) (P.presheaf.map f z)) = F.map g (tilde.toOpen T₀ W z)
  have hn := congr($(α.naturality g) (P.presheaf.map f z))
  change α.app (op (basicOpen r)) (P.presheaf.map g (P.presheaf.map f z)) =
    F.map g (α.app (op W) (P.presheaf.map f z)) at hn
  have hc : P.presheaf.map g (P.presheaf.map f z) = specPresheafBasicOpenRestriction P r z := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have ht := congr($(tilde.toOpen_res T₀ W (basicOpen r) g.unop) z)
  exact hn.symm.trans ((congrArg (fun t ↦ α.app (op (basicOpen r)) t) hc).trans
    ((specPresheafSheafificationIsoTilde_basicOpen_restriction P h r z).trans ht.symm))

end Affine

end QtSelection.Geometry.Canonical
