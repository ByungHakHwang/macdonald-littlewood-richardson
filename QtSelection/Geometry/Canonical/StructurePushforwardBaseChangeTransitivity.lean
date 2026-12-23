import QtSelection.Geometry.Canonical.StructurePushforwardBaseChangeMate
import QtSelection.Geometry.Canonical.ModuleMorphismGluing

/-!
# Composition for structure direct image base change
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

private abbrev directImageStructure {V W : Scheme.{u}} (f : V ⟶ W) : W.Modules :=
  (Scheme.Modules.pushforward f).obj (SheafOfModules.unit V.ringCatSheaf)

variable {X Y X' Y' X'' Y'' : Scheme.{u}} {p : Y ⟶ X} {j : X' ⟶ X}
  {q : Y' ⟶ X'} {g : Y' ⟶ Y} {i : X'' ⟶ X'} {d : Y'' ⟶ Y'} {s : Y'' ⟶ X''}

/-- On each open the untransposed comparison applies the source map on
regular functions and restricts it to the prescribed preimage. -/
theorem structurePushforwardBaseChangeAdjoint_app (comm : g ≫ p = q ≫ j)
    (U : X.Opens) (x : Γ(Y, p ⁻¹ᵁ U)) :
    (structurePushforwardBaseChangeAdjoint comm).app U x =
      g.appLE (p ⁻¹ᵁ U) (q ⁻¹ᵁ (j ⁻¹ᵁ U)) (by
        change (q ≫ j) ⁻¹ᵁ U ≤ (g ≫ p) ⁻¹ᵁ U
        rw [comm]) x := by
  simp only [structurePushforwardBaseChangeAdjoint, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardComp_inv_app_app,
    Scheme.Modules.pushforward_map_app, Scheme.Modules.pushforwardCongr_hom_app_app]
  let F := Scheme.Modules.presheaf (SheafOfModules.unit Y'.ringCatSheaf)
  let k : g ⁻¹ᵁ (p ⁻¹ᵁ U) = q ⁻¹ᵁ (j ⁻¹ᵁ U) :=
    congrArg (fun f : Y' ⟶ X ↦ f ⁻¹ᵁ U) comm
  change F.map (eqToHom k.symm).op (g.app (p ⁻¹ᵁ U) x) = _
  change Y'.presheaf.map (eqToHom k.symm).op (g.app (p ⁻¹ᵁ U) x) =
    Y'.presheaf.map (homOfLE k.ge).op (g.app (p ⁻¹ᵁ U) x)
  exact congrArg (fun i : op (g ⁻¹ᵁ (p ⁻¹ᵁ U)) ⟶ op (q ⁻¹ᵁ (j ⁻¹ᵁ U)) ↦
    Y'.presheaf.map i (g.app (p ⁻¹ᵁ U) x)) (Subsingleton.elim _ _)

private theorem structurePushforwardBaseChangeAdjoint_paste
    (h : g ≫ p = q ≫ j) (k : d ≫ q = s ≫ i) :
    structurePushforwardBaseChangeAdjoint (p := p) (q := s) (g := d ≫ g) (j := i ≫ j)
        (by rw [Category.assoc, h, ← Category.assoc, k, Category.assoc]) =
      structurePushforwardBaseChangeAdjoint h ≫
        (Scheme.Modules.pushforward j).map (structurePushforwardBaseChangeAdjoint k) ≫
        (Scheme.Modules.pushforwardComp i j).hom.app (directImageStructure s) := by
  ext U : 1
  apply ConcreteCategory.hom_ext
  intro x
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforward_map_app,
    structurePushforwardBaseChangeAdjoint_app]
  change (d ≫ g).appLE (p ⁻¹ᵁ U) (s ⁻¹ᵁ (i ⁻¹ᵁ (j ⁻¹ᵁ U))) _ x =
    d.appLE (q ⁻¹ᵁ (j ⁻¹ᵁ U)) (s ⁻¹ᵁ (i ⁻¹ᵁ (j ⁻¹ᵁ U))) _
      (g.appLE (p ⁻¹ᵁ U) (q ⁻¹ᵁ (j ⁻¹ᵁ U)) _ x)
  exact (congrArg (fun f : Γ(Y, p ⁻¹ᵁ U) ⟶ Γ(Y'', s ⁻¹ᵁ (i ⁻¹ᵁ (j ⁻¹ᵁ U))) ↦ f x)
    (Scheme.Hom.appLE_comp_appLE d g _ _ _ _ _)).symm

private theorem homEquiv_pasted {D E F : Type*} [Category D] [Category E] [Category F]
    {L₁ : D ⥤ E} {R₁ : E ⥤ D} {L₂ : E ⥤ F} {R₂ : F ⥤ E} {L : D ⥤ F} {R : F ⥤ D}
    (A : L₁ ⊣ R₁) (B : L₂ ⊣ R₂) (C : L ⊣ R)
    (e : L₁ ⋙ L₂ ≅ L) (f : R₂ ⋙ R₁ ≅ R)
    (hf : conjugateEquiv (A.comp B) C e.inv = f.hom)
    {M : D} {N : E} {P : F} (a : L₁.obj M ⟶ N) (b : L₂.obj N ⟶ P) :
    C.homEquiv M P (e.inv.app M ≫ L₂.map a ≫ b) =
      A.homEquiv M N a ≫ R₁.map (B.homEquiv N P b) ≫ f.hom.app P := by
  let m := L₂.map a ≫ b
  have h : (A.comp B).homEquiv M P m =
      A.homEquiv M N a ≫ R₁.map (B.homEquiv N P b) := by
    rw [Adjunction.comp_homEquiv]
    change A.homEquiv M _ (B.homEquiv _ P (L₂.map a ≫ b)) = _
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  have hunit := unit_conjugateEquiv (A.comp B) C e.inv M
  rw [hf] at hunit
  change C.homEquiv M P (e.inv.app M ≫ m) = _
  calc
    C.homEquiv M P (e.inv.app M ≫ m) = (C.unit.app M ≫ R.map (e.inv.app M)) ≫ R.map m := by
      rw [Adjunction.homEquiv_unit, R.map_comp, Category.assoc]
    _ = ((A.comp B).unit.app M ≫ f.hom.app _) ≫ R.map m :=
      congrArg (fun k ↦ k ≫ R.map m) hunit.symm
    _ = (A.comp B).homEquiv M P m ≫ f.hom.app P := by
      rw [Adjunction.homEquiv_unit, Category.assoc, Category.assoc, f.hom.naturality m]
      rfl
    _ = _ := (congrArg (fun k ↦ k ≫ f.hom.app P) h).trans (Category.assoc _ _ _)

/-- Ordinary base change on actual structure direct images composes
along consecutive commutative squares. -/
theorem structurePushforwardBaseChangeMorphism_paste
    (h : g ≫ p = q ≫ j) (k : d ≫ q = s ≫ i) :
    structurePushforwardBaseChangeMorphism (p := p) (q := s) (g := d ≫ g) (j := i ≫ j)
        (by rw [Category.assoc, h, ← Category.assoc, k, Category.assoc]) =
      (Scheme.Modules.pullbackComp i j).inv.app (directImageStructure p) ≫
        (Scheme.Modules.pullback i).map (structurePushforwardBaseChangeMorphism h) ≫
        structurePushforwardBaseChangeMorphism k := by
  let C := Scheme.Modules.pullbackPushforwardAdjunction (i ≫ j)
  let M := directImageStructure p
  let P := directImageStructure s
  let A := Scheme.Modules.pullbackPushforwardAdjunction j
  let B := Scheme.Modules.pullbackPushforwardAdjunction i
  let e := Scheme.Modules.pullbackComp i j
  let f := Scheme.Modules.pushforwardComp i j
  let α := structurePushforwardBaseChangeMorphism h
  let β := structurePushforwardBaseChangeMorphism k
  have eq := homEquiv_pasted A B C e f (Scheme.Modules.conjugateEquiv_pullbackComp_inv i j) α β
  have ha : A.homEquiv _ _ α = structurePushforwardBaseChangeAdjoint h :=
    structurePushforwardBaseChangeMorphism_adjoint h
  have hb : B.homEquiv _ _ β = structurePushforwardBaseChangeAdjoint k :=
    structurePushforwardBaseChangeMorphism_adjoint k
  have eq' := eq.trans (congrArg₂ (fun x y ↦ x ≫ (Scheme.Modules.pushforward j).map y ≫ f.hom.app P) ha hb)
  exact (C.homEquiv M P).injective ((structurePushforwardBaseChangeMorphism_adjoint _).trans
    ((structurePushforwardBaseChangeAdjoint_paste h k).trans eq'.symm))

section OpenSquare

variable [IsOpenImmersion j] [IsOpenImmersion g]

/-- For a cartesian open-immersion square, ordinary structure base change
is invertible. This uses the ordinary adjunction, including for the open
embedding on the base. -/
theorem isIso_structurePushforwardBaseChangeMorphism_of_openSquare
    (h : g ≫ p = q ≫ j) (hr : g.opensRange = p ⁻¹ᵁ j.opensRange) :
    IsIso (structurePushforwardBaseChangeMorphism h) := by
  let A := Scheme.Modules.restrictAdjunction j
  let B := Scheme.Modules.pullbackPushforwardAdjunction j
  let M := directImageStructure p
  let N := directImageStructure q
  let e := Scheme.Modules.restrictFunctorIsoPullback j
  let α := structurePushforwardBaseChangeMorphism h
  let β := (A.homEquiv M N).symm (structurePushforwardBaseChangeAdjoint h)
  have he : e.hom.app M ≫ α = β := by
    apply (A.homEquiv M N).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    have hex : A.homEquiv M ((Scheme.Modules.pullback j).obj M) (e.hom.app M) = B.unit.app M :=
      Adjunction.homEquiv_leftAdjointUniq_hom_app A B M
    rw [hex]
    exact (structurePushforwardBaseChangeMorphism_adjoint h)
  suffices IsIso β by
    suffices IsIso (e.hom.app M ≫ α) from IsIso.of_isIso_comp_left (e.hom.app M) α
    rwa [he]
  have hβ : β = (Scheme.Modules.restrictFunctor j).map (structurePushforwardBaseChangeAdjoint h) ≫
      A.counit.app N := by
    rfl
  rw [hβ]
  have hc : IsIso (A.counit.app N) :=
    inferInstanceAs (IsIso ((Scheme.Modules.restrictFunctorAdjCounitIso j).hom.app N))
  suffices IsIso ((Scheme.Modules.restrictFunctor j).map (structurePushforwardBaseChangeAdjoint h)) by
    infer_instance
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  let V := j ''ᵁ U
  change IsIso ((structurePushforwardBaseChangeAdjoint h).app V)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hV : p ⁻¹ᵁ V ≤ g.opensRange := by
    rw [hr]
    exact p.preimage_mono (by
      intro y hy
      obtain ⟨z, _, rfl⟩ := hy
      exact ⟨z, rfl⟩)
  have hk : g ⁻¹ᵁ (p ⁻¹ᵁ V) = q ⁻¹ᵁ (j ⁻¹ᵁ V) := congrArg
    (fun f : Y' ⟶ X ↦ f ⁻¹ᵁ V) h
  have hf : IsIso (g.appLE (p ⁻¹ᵁ V) (q ⁻¹ᵁ (j ⁻¹ᵁ V)) hk.ge) := by
    have hg := g.isIso_app _ hV
    have eq : g.appLE (p ⁻¹ᵁ V) (q ⁻¹ᵁ (j ⁻¹ᵁ V)) hk.ge =
        g.app (p ⁻¹ᵁ V) ≫ Y'.presheaf.map (eqToHom hk.symm).op := by
      unfold Scheme.Hom.appLE
      congr 2
    rw [eq]
    infer_instance
  have hb := ConcreteCategory.bijective_of_isIso
    (g.appLE (p ⁻¹ᵁ V) (q ⁻¹ᵁ (j ⁻¹ᵁ V)) hk.ge)
  have eq : ⇑((structurePushforwardBaseChangeAdjoint h).app V) =
      ⇑(g.appLE (p ⁻¹ᵁ V) (q ⁻¹ᵁ (j ⁻¹ᵁ V)) hk.ge) :=
    funext (structurePushforwardBaseChangeAdjoint_app h V)
  exact eq ▸ hb

end OpenSquare

section Global

variable {S T U V : Scheme.{u}} {i₀ : S ⟶ X} {r : T ⟶ X'}
  {c : U ⟶ Y} {d₀ : V ⟶ Y'} {g₀ : V ⟶ U} {p₀ : U ⟶ S} {q₀ : V ⟶ T}
  {j₀ : T ⟶ S}

private theorem isIso_structurePushforwardBaseChangeMorphism_congr
    {j' : X' ⟶ X} {g' : Y' ⟶ Y}
    (h : g ≫ p = q ≫ j) (h' : g' ≫ p = q ≫ j')
    (e : g = g') (e' : j = j') :
    IsIso (structurePushforwardBaseChangeMorphism h) ↔
      IsIso (structurePushforwardBaseChangeMorphism h') := by
  subst g' j'
  rfl

private theorem isIso_pullback_map_structurePushforwardBaseChangeMorphism
    (h : g ≫ p = q ≫ j) (hc : c ≫ p = p₀ ≫ i₀) (hd : d₀ ≫ q = q₀ ≫ r)
    (h₀ : g₀ ≫ p₀ = q₀ ≫ j₀) (hg : d₀ ≫ g = g₀ ≫ c) (hr : r ≫ j = j₀ ≫ i₀)
    [IsIso (structurePushforwardBaseChangeMorphism hc)]
    [IsIso (structurePushforwardBaseChangeMorphism hd)]
    [IsIso (structurePushforwardBaseChangeMorphism h₀)] :
    IsIso ((Scheme.Modules.pullback r).map (structurePushforwardBaseChangeMorphism h)) := by
  have ha : (g₀ ≫ c) ≫ p = q₀ ≫ (j₀ ≫ i₀) := by
    rw [Category.assoc, hc, ← Category.assoc, h₀, Category.assoc]
  have hb : (d₀ ≫ g) ≫ p = q₀ ≫ (r ≫ j) := by
    rw [Category.assoc, h, ← Category.assoc, hd, Category.assoc]
  have hi : IsIso (structurePushforwardBaseChangeMorphism ha) := by
    rw [structurePushforwardBaseChangeMorphism_paste hc h₀]
    infer_instance
  have hi' : IsIso (structurePushforwardBaseChangeMorphism hb) :=
    (isIso_structurePushforwardBaseChangeMorphism_congr hb ha hg hr).mpr hi
  rw [structurePushforwardBaseChangeMorphism_paste h hd] at hi'
  have : IsIso ((Scheme.Modules.pullback r).map (structurePushforwardBaseChangeMorphism h) ≫
      structurePushforwardBaseChangeMorphism hd) :=
    IsIso.of_isIso_comp_left ((Scheme.Modules.pullbackComp r j).inv.app (directImageStructure p)) _
  exact IsIso.of_isIso_comp_right
    ((Scheme.Modules.pullback r).map (structurePushforwardBaseChangeMorphism h))
    (structurePushforwardBaseChangeMorphism hd)

/-- Ordinary structure base change for an affine morphism is an
isomorphism after arbitrary base change. -/
theorem isIso_structurePushforwardBaseChangeMorphism [IsAffineHom p]
    (H : IsPullback g q p j) : IsIso (structurePushforwardBaseChangeMorphism H.w) := by
  let ι := {U : X.Opens // IsAffineOpen U}
  let W : ι → X'.Opens := fun U ↦ j ⁻¹ᵁ U.val
  have hW : ⨆ U, W U = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (x := j x) (U := ⊤) (by simp)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hx⟩
  apply moduleMorphism_isIso_of_restrictCover W hW
  intro Ui
  let U := Ui.val
  let hU := Ui.prop
  let P := p ⁻¹ᵁ U
  let Q := W Ui
  let Z := q ⁻¹ᵁ Q
  have hZ : Z = g ⁻¹ᵁ P := congrArg (fun f : Y' ⟶ X ↦ f ⁻¹ᵁ U) H.w.symm
  let p₁ := p ∣_ U
  let q₀ := q ∣_ Q
  let j₁ := j ∣_ U
  let g₀ := g.resLE P Z hZ.le
  have H₁ : IsPullback g₀ q₀ p₁ j₁ := by
    have hInf : Z = g ⁻¹ᵁ P ⊓ q ⁻¹ᵁ Q := by simp [Z, ← hZ]
    have h := Scheme.Hom.isPullback_resLE H (US := U) (UT := Q) (UX := P) le_rfl le_rfl hInf
    change IsPullback (g.resLE P Z hZ.le) (q.resLE Q (q ⁻¹ᵁ Q) le_rfl)
      (p.resLE U (p ⁻¹ᵁ U) le_rfl) (j.resLE U (j ⁻¹ᵁ U) le_rfl) at h
    rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.resLE_eq_morphismRestrict,
      Scheme.Hom.resLE_eq_morphismRestrict] at h
    exact h
  let p₀ := p₁ ≫ hU.isoSpec.hom
  let j₀ := j₁ ≫ hU.isoSpec.hom
  let i₀ := hU.fromSpec
  have H₀ : IsPullback g₀ q₀ p₀ j₀ := H₁.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    hU.isoSpec (by simp) (by simp) (by simp [p₀]) (by simp [j₀])
  let _ : IsAffineHom p₀ := by
    have : IsAffineHom p₁ := IsZariskiLocalAtTarget.restrict (show IsAffineHom p from inferInstance) U
    dsimp only [p₀]
    infer_instance
  have hc : P.ι ≫ p = p₀ ≫ i₀ := by
    change P.ι ≫ p = (p₁ ≫ hU.isoSpec.hom) ≫ hU.fromSpec
    rw [Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec]
    exact (morphismRestrict_ι p U).symm
  have hd : Z.ι ≫ q = q₀ ≫ Q.ι := (morphismRestrict_ι q Q).symm
  have hg : Z.ι ≫ g = g₀ ≫ P.ι := (g.resLE_comp_ι hZ.le).symm
  have hr : Q.ι ≫ j = j₀ ≫ i₀ := by
    change Q.ι ≫ j = (j₁ ≫ hU.isoSpec.hom) ≫ hU.fromSpec
    rw [Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec]
    exact (morphismRestrict_ι j U).symm
  have hrc : P.ι.opensRange = p ⁻¹ᵁ i₀.opensRange := by
    rw [Scheme.Opens.opensRange_ι, IsAffineOpen.opensRange_fromSpec hU]
  have hrd : Z.ι.opensRange = q ⁻¹ᵁ Q.ι.opensRange := by simp [Z, Scheme.Opens.opensRange_ι]
  have : IsIso (structurePushforwardBaseChangeMorphism hc) :=
    isIso_structurePushforwardBaseChangeMorphism_of_openSquare hc hrc
  have : IsIso (structurePushforwardBaseChangeMorphism hd) :=
    isIso_structurePushforwardBaseChangeMorphism_of_openSquare hd hrd
  have : IsIso (structurePushforwardBaseChangeMorphism H₀.w) :=
    isIso_structurePushforwardBaseChangeMorphism_of_spec H₀
  have : IsIso ((Scheme.Modules.pullback Q.ι).map (structurePushforwardBaseChangeMorphism H.w)) :=
    isIso_pullback_map_structurePushforwardBaseChangeMorphism H.w hc hd H₀.w hg hr
  let e := Scheme.Modules.restrictFunctorIsoPullback Q.ι
  let m := structurePushforwardBaseChangeMorphism H.w
  have : IsIso ((Scheme.Modules.restrictFunctor Q.ι).map m ≫ e.hom.app _) := by
    rw [e.hom.naturality m]
    infer_instance
  change IsIso ((Scheme.Modules.restrictFunctor Q.ι).map m)
  exact IsIso.of_isIso_comp_right ((Scheme.Modules.restrictFunctor Q.ι).map m)
    (e.hom.app (directImageStructure q))

/-- The canonical structure-module direct image base change isomorphism
for an affine morphism and an arbitrary cartesian square. -/
def structurePushforwardBaseChangeIso [IsAffineHom p] (H : IsPullback g q p j) :
    (Scheme.Modules.pullback j).obj (directImageStructure p) ≅ directImageStructure q := by
  have := isIso_structurePushforwardBaseChangeMorphism H
  exact asIso (structurePushforwardBaseChangeMorphism H.w)

end Global

end QtSelection.Geometry.Canonical
