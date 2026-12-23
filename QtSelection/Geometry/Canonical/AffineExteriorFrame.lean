import QtSelection.Geometry.Canonical.AffineSheafificationEvaluation
import QtSelection.Upstream.NYLL.SchemeTheory.Modules.Tensor.TensorSections

/-!
# Frames from affine exterior differential sections

A section that freely generates the top exterior differential module of an
affine open also freely generates its sheafification on that open.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Scheme.Modules
open scoped MonoidalCategory

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The section associated to a generator of a free rank-one module is a
frame of the associated sheaf. -/
theorem isFrameOn_tilde_toOpen_top {A : CommRingCat.{u}} {N : ModuleCat A} (z : N)
    (hz : Function.Bijective (fun r : A => r • z)) :
    IsFrameOn (M := tilde N) (U := ⊤) (tilde.toOpen N ⊤ z) ⊤ := by
  let φ := (LinearEquiv.ofBijective (LinearMap.toSpanSingleton A N z) hz).toModuleIso
  let e : (𝟙_ (Spec A).Modules) ≅ tilde N := tildeSelf.symm ≪≫ (tilde.functor A).mapIso φ
  have hφ : φ.hom (1 : A) = z := one_smul _ _
  have h₁ : tilde.toOpen (ModuleCat.of A A) ⊤ (1 : A) = unitSection (X := Spec A) ⊤ := by
    change (Scheme.ΓSpecIso A).inv (1 : A) = (1 : Γ(Spec A, ⊤))
    exact map_one _
  have he := congr($(tilde.toOpen_map_app φ.hom ⊤) (1 : A))
  change e.hom.app ⊤ (tilde.toOpen (ModuleCat.of A A) ⊤ (1 : A)) =
    tilde.toOpen N ⊤ (φ.hom (1 : A)) at he
  rw [h₁, hφ] at he
  rw [← he]
  exact (isFrameOn_unitSection (U := (⊤ : (Spec A).Opens)) ⊤).map_iso e

set_option backward.isDefEq.respectTransparency false in
/-- A free generator of the full module of sections of an affine presheaf
with the localization property becomes a frame after sheafification. -/
theorem isFrameOn_sheafify_of_specPresheaf {A : CommRingCat.{u}}
    (P : (Spec A).PresheafOfModules)
    (h : ∀ r : A, IsLocalizedModule.Away r (specPresheafBasicOpenRestriction P r))
    (z : P.obj (op ⊤))
    (hz : Function.Bijective (fun r : Γ(Spec A, ⊤) => r • z)) :
    IsFrameOn (M := (PresheafOfModules.sheafification (𝟙 (Spec A).ringCatSheaf.obj)).obj P)
      (U := ⊤) ((CategoryTheory.toSheafify (Opens.grothendieckTopology (Spec A))
        P.presheaf).app (op ⊤) z) ⊤ := by
  let N := (specPresheafInModuleCat P).obj (op ⊤)
  have hz' : Function.Bijective (fun r : A => r • (show N from z)) := by
    let g : A → Γ(Spec A, ⊤) := (Scheme.ΓSpecIso A).inv
    have hg : Function.Bijective g := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv
    have hs : (fun r : A => r • (show N from z)) =
        (fun r : Γ(Spec A, ⊤) => r • z) ∘ g := by
      funext r
      change ((Spec A).ringCatSheaf.obj.map
        ((Limits.initialOpOfTerminal Limits.isTerminalTop).to (op (⊤ : (Spec A).Opens))) (g r)) • z =
          g r • z
      let K : (Spec A).Opensᵒᵖ ⥤ RingCat := (Spec A).ringCatSheaf.obj
      let T := op (⊤ : (Spec A).Opens)
      let i := (Limits.initialOpOfTerminal Limits.isTerminalTop).to T
      have hi : K.map i = 𝟙 (K.obj T) := by
        rw [show i = 𝟙 T from Subsingleton.elim _ _, K.map_id]
      exact congrArg (fun j : K.obj T ⟶ K.obj T => j (g r) • z) hi
    rw [hs]
    exact hz.comp hg
  let F : (Spec A).Modules := (PresheafOfModules.sheafification (𝟙 (Spec A).ringCatSheaf.obj)).obj P
  let e : F ≅ tilde N := specPresheafSheafificationIsoTilde P h
  let s : Γ(F, ⊤) := (CategoryTheory.toSheafify (Opens.grothendieckTopology (Spec A))
    P.presheaf).app (op ⊤) z
  have he := specPresheafSheafificationIsoTilde_open_restriction P h ⊤ (show N from z)
  rw [show (homOfLE (le_top : (⊤ : (Spec A).Opens) ≤ ⊤)).op = 𝟙 _ from Subsingleton.elim _ _,
    P.map_id] at he
  change e.hom.app ⊤ s = tilde.toOpen N ⊤ z at he
  have he' : e.inv.app ⊤ (tilde.toOpen N ⊤ z) = s := by
    rw [← he]
    change (e.hom.app ⊤ ≫ e.inv.app ⊤) s = s
    rw [← Hom.comp_app, e.hom_inv_id, Hom.id_app]
    rfl
  change IsFrameOn s ⊤
  exact he' ▸ (isFrameOn_tilde_toOpen_top (A := A) (N := N) z hz').map_iso e.symm

set_option backward.isDefEq.respectTransparency false in
/-- A frame of the restriction of a module is a frame on the corresponding
open of the ambient scheme. -/
theorem isFrameOn_image_of_restrict {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    {M : Y.Modules} {V : X.Opens} {s : Γ(M.restrict j, V)} (hs : IsFrameOn s V) :
    IsFrameOn ((M.restrictAppIso j V).hom s) (j ''ᵁ V) := by
  suffices hb : ∀ (W : X.Opens) (hW : W ≤ V),
    Function.Bijective (fun r : Γ(Y, j ''ᵁ W) => r • M.presheaf.map
      (homOfLE (j.image_mono hW)).op ((M.restrictAppIso j V).hom s)) by
    intro W hW _
    obtain ⟨W', h⟩ := (IsOpenImmersion.opensEquiv j).surjective
      ⟨W, hW.trans (j.image_le_opensRange V)⟩
    have e : j ''ᵁ W' = W := congrArg Subtype.val h
    subst W
    exact hb W' ((j.image_le_image_iff _ _).mp hW)
  intro W hW
  let a := (j.appIso W).inv
  let b := (M.restrictAppIso j W).hom
  have ha := ConcreteCategory.bijective_of_isIso a
  have hb := ConcreteCategory.bijective_of_isIso b
  apply (Function.Bijective.of_comp_iff _ ha).mp
  have he : (fun r : Γ(Y, j ''ᵁ W) => r • M.presheaf.map
      (homOfLE (j.image_mono hW)).op ((M.restrictAppIso j V).hom s)) ∘ a =
      b ∘ (fun r : Γ(X, W) => r • (M.restrict j).presheaf.map (homOfLE hW).op s) := by
    funext r
    exact rfl
  rw [he]
  exact hb.comp (hs.bijective hW hW)

set_option backward.isDefEq.respectTransparency false in
private theorem relativeExteriorCotangentSpec_isLocalizedModule_morphism
    (S : Type u) [CommRing S] {A : CommRingCat.{u}} (f : Spec A ⟶ Spec (CommRingCat.of S))
    (n : ℕ) (r : A) :
    IsLocalizedModule.Away r
      (specPresheafBasicOpenRestriction (relativeExteriorCotangentPresheaf S f n) r) := by
  obtain ⟨g, rfl : Spec.map g = f⟩ := Spec.homEquiv.symm.surjective f
  let : Algebra S A := g.hom.toAlgebra
  exact relativeExteriorCotangentSpec_isLocalizedModule S A n r

set_option backward.isDefEq.respectTransparency false in
private theorem isFrameOn_relativeExteriorCotangent_image_of_spec
    (S : Type u) [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (n : ℕ)
    {A : CommRingCat.{u}} (j : Spec A ⟶ X) [IsOpenImmersion j]
    (z : (relativeExteriorCotangentPresheaf S f n).obj (op (j ''ᵁ ⊤)))
    (hz : Function.Bijective (fun r : Γ(X, j ''ᵁ ⊤) => r • z)) :
    IsFrameOn (M := relativeExteriorCotangentSheaf S f n) (U := j ''ᵁ ⊤)
      ((CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        (relativeExteriorCotangentPresheaf S f n).presheaf).app (op (j ''ᵁ ⊤)) z) (j ''ᵁ ⊤) := by
  let Q := relativeExteriorCotangentPresheaf S f n
  let P := relativeExteriorCotangentPresheaf S (j ≫ f) n
  let M := relativeExteriorCotangentSheaf S f n
  let e := relativeExteriorCotangentPresheafRestrictIso S j f n
  let e₀ : P.obj (op ⊤) ≅ ((schemePresheafRestrict j).obj Q).obj (op ⊤) :=
    ⟨e.hom.app _, e.inv.app _,
      congrArg (fun k => PresheafOfModules.Hom.app k (op ⊤)) e.hom_inv_id,
      congrArg (fun k => PresheafOfModules.Hom.app k (op ⊤)) e.inv_hom_id⟩
  let v : P.obj (op ⊤) := e₀.inv z
  have hv : e₀.hom v = z := e₀.toLinearEquiv.apply_symm_apply z
  have hgen : Function.Bijective (fun r : Γ(Spec A, ⊤) => r • v) := by
    let b := (j.appIso ⊤).inv
    have hb := ConcreteCategory.bijective_of_isIso b
    have he := e₀.toLinearEquiv.bijective
    apply (Function.Bijective.of_comp_iff' he _).mp
    have hfun : e₀.toLinearEquiv ∘ (fun r : Γ(Spec A, ⊤) => r • v) =
        (fun r : Γ(X, j ''ᵁ ⊤) => r • z) ∘ b := by
      funext r
      change e₀.hom (r • v) = (b r : Γ(X, j ''ᵁ ⊤)) • z
      rw [e₀.hom.hom.map_smul]
      change b r • (show Q.obj (op (j ''ᵁ ⊤)) from e₀.hom v) = b r • z
      exact congrArg (fun x : Q.obj (op (j ''ᵁ ⊤)) => b r • x) hv
    rw [hfun]
    exact hz.comp hb
  let s := (CategoryTheory.toSheafify (Opens.grothendieckTopology (Spec A)) P.presheaf).app (op ⊤) v
  have hs := isFrameOn_sheafify_of_specPresheaf P
    (relativeExteriorCotangentSpec_isLocalizedModule_morphism S (j ≫ f) n) v hgen
  let e' := relativeExteriorCotangentSheafRestrictIso S j f n
  have hs' : IsFrameOn (e'.hom.app ⊤ s) ⊤ := hs.map_iso e'
  have h := congr($(relativeExteriorCotangentSheafRestrictIso_hom_toSheafify S j f n).app (op ⊤) v)
  change (M.restrictAppIso j ⊤).hom (e'.hom.app ⊤ s) =
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) Q.presheaf).app
      (op (j ''ᵁ ⊤)) (e₀.hom v) at h
  rw [hv] at h
  rw [← h]
  exact isFrameOn_image_of_restrict j hs'

set_option backward.isDefEq.respectTransparency false in
/-- A free generator on an affine open of the exterior cotangent presheaf
becomes a frame of the exterior cotangent sheaf on that open. -/
theorem isFrameOn_relativeExteriorCotangentSheafify_of_isAffineOpen
    (S : Type u) [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (n : ℕ)
    {U : X.Opens} (hU : IsAffineOpen U) (z : (relativeExteriorCotangentPresheaf S f n).obj (op U))
    (hz : Function.Bijective (fun r : Γ(X, U) => r • z)) :
    IsFrameOn (M := relativeExteriorCotangentSheaf S f n) (U := U)
      ((CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        (relativeExteriorCotangentPresheaf S f n).presheaf).app (op U) z) U := by
  let j := hU.fromSpec
  have hImage : j ''ᵁ ⊤ = U := j.image_top_eq_opensRange.trans hU.opensRange_fromSpec
  suffices H : ∀ (W : X.Opens), j ''ᵁ ⊤ = W →
    ∀ (a : (relativeExteriorCotangentPresheaf S f n).obj (op W)),
      Function.Bijective (fun r : Γ(X, W) => r • a) →
      IsFrameOn (M := relativeExteriorCotangentSheaf S f n) (U := W)
        ((CategoryTheory.toSheafify (Opens.grothendieckTopology X)
          (relativeExteriorCotangentPresheaf S f n).presheaf).app (op W) a) W from H U hImage z hz
  intro W hW
  subst W
  exact isFrameOn_relativeExteriorCotangent_image_of_spec S f n j

end QtSelection.Geometry.Canonical
