import QtSelection.Geometry.Canonical.ModuleMorphismGluing
import QtSelection.Upstream.NYLL.SchemeTheory.Modules.InternalHomSheaf

/-!
# Internal Hom of scheme modules and its section maps
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace PresheafOfModules

variable {C : Type u} [Category.{u} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  {F G H N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)}

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition in the source of the presheaf internal Hom. -/
def ihomPrecomp (ψ : G ⟶ F) : ihomObj F N ⟶ ihomObj G N where
  app X := ModuleCat.ofHom {
    toFun φ := ⟨fun Y f ↦ (φ.1 f).comp (ψ.app Y).hom, by
      intro Y Z f g x
      change N.map g (φ.1 f (ψ.app Y x)) = φ.1 (f ≫ g) (ψ.app Z (G.map g x))
      rw [φ.2 f g, naturality_apply]⟩
    map_add' := by
      intro φ η
      apply InternalHom.naturalFamilies_ext
      intro Y f x
      rfl
    map_smul' := by
      intro a φ
      apply InternalHom.naturalFamilies_ext
      intro Y f x
      rfl }
  naturality {X Y} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply InternalHom.naturalFamilies_ext
    intro Z g z
    rfl

@[simp] theorem ihomPrecomp_app_val (ψ : G ⟶ F) {X Y : Cᵒᵖ} (φ : (ihomObj F N).obj X)
    (f : X ⟶ Y) (y : G.obj Y) :
    ((ihomPrecomp (N := N) ψ).app X φ).1 f y = φ.1 f (ψ.app Y y) := rfl

@[simp] theorem ihomPrecomp_id : ihomPrecomp (N := N) (𝟙 F) = 𝟙 (ihomObj F N) := by
  apply hom_ext
  intro X
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply InternalHom.naturalFamilies_ext
  intro Y f x
  rfl

@[simp] theorem ihomPrecomp_comp (ψ : H ⟶ G) (θ : G ⟶ F) :
    ihomPrecomp (N := N) (ψ ≫ θ) = ihomPrecomp θ ≫ ihomPrecomp ψ := by
  apply hom_ext
  intro X
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply InternalHom.naturalFamilies_ext
  intro Y f x
  rfl

@[simp] theorem ihomPrecomp_zero : ihomPrecomp (N := N) (0 : G ⟶ F) = 0 := by
  apply hom_ext
  intro X
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply InternalHom.naturalFamilies_ext
  intro Y f x
  rw [ihomPrecomp_app_val]
  exact (φ.1 f).map_zero

@[simp] theorem ihomPrecomp_add (ψ θ : G ⟶ F) :
    ihomPrecomp (N := N) (ψ + θ) = ihomPrecomp ψ + ihomPrecomp θ := by
  apply hom_ext
  intro X
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply InternalHom.naturalFamilies_ext
  intro Y f x
  exact (φ.1 f).map_add _ _

end PresheafOfModules

namespace QtSelection.Geometry.Canonical

open PresheafOfModules

variable {X : Scheme.{u}} {M N P : X.Modules}

/-- The actual sheaf of internal Hom between two scheme modules. -/
def schemeModuleInternalHom (M N : X.Modules) : X.Modules :=
  ⟨ihomObj (R := X.presheaf) M.val N.val, isSheaf_ihomObj M.val N.val N.isSheaf⟩

/-- A morphism of scheme modules acts on internal Hom by precomposition. -/
def schemeModuleInternalHomPrecomp (ψ : P ⟶ M) :
    schemeModuleInternalHom M N ⟶ schemeModuleInternalHom P N :=
  ⟨ihomPrecomp (R := X.presheaf) ψ.val⟩

@[simp] theorem schemeModuleInternalHomPrecomp_comp {Q : X.Modules} (ψ : Q ⟶ P) (θ : P ⟶ M) :
    schemeModuleInternalHomPrecomp (N := N) (ψ ≫ θ) =
      schemeModuleInternalHomPrecomp θ ≫ schemeModuleInternalHomPrecomp ψ := by
  apply SheafOfModules.hom_ext
  exact ihomPrecomp_comp ψ.val θ.val

@[simp] theorem schemeModuleInternalHomPrecomp_id :
    schemeModuleInternalHomPrecomp (N := N) (𝟙 M) = 𝟙 (schemeModuleInternalHom M N) := by
  apply SheafOfModules.hom_ext
  exact ihomPrecomp_id

@[simp] theorem schemeModuleInternalHomPrecomp_zero :
    schemeModuleInternalHomPrecomp (N := N) (0 : P ⟶ M) = 0 := by
  apply SheafOfModules.hom_ext
  exact ihomPrecomp_zero

@[simp] theorem schemeModuleInternalHomPrecomp_add (ψ θ : P ⟶ M) :
    schemeModuleInternalHomPrecomp (N := N) (ψ + θ) =
      schemeModuleInternalHomPrecomp ψ + schemeModuleInternalHomPrecomp θ := by
  apply SheafOfModules.hom_ext
  exact ihomPrecomp_add ψ.val θ.val

/-- The contravariant internal-Hom functor with a fixed target sheaf. -/
def schemeModuleInternalHomFunctor (N : X.Modules) : X.Modulesᵒᵖ ⥤ X.Modules where
  obj M := schemeModuleInternalHom M.unop N
  map ψ := schemeModuleInternalHomPrecomp ψ.unop
  map_id _ := schemeModuleInternalHomPrecomp_id
  map_comp ψ θ := schemeModuleInternalHomPrecomp_comp θ.unop ψ.unop

instance (N : X.Modules) : (schemeModuleInternalHomFunctor N).Additive where
  map_add := by
    intro U V ψ θ
    exact schemeModuleInternalHomPrecomp_add ψ.unop θ.unop

set_option backward.isDefEq.respectTransparency false in
/-- Sections of internal Hom over an open are the module morphisms on the
over site of that open. -/
def schemeModuleInternalHomSectionsOverEquiv (M N : X.Modules) (U : X.Opens) :
    Γ(schemeModuleInternalHom M N, U) ≃ (M.over U ⟶ N.over U) where
  toFun φ := ⟨{
    app V := ModuleCat.ofHom (φ.1 V.unop.hom.op)
    naturality {V W} k := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change φ.1 W.unop.hom.op (M.val.map k.unop.left.op x) =
        N.val.map k.unop.left.op (φ.1 V.unop.hom.op x)
      exact (InternalHom.congr_app φ (by rw [← op_comp, Over.w]) _).trans
        (φ.2 V.unop.hom.op k.unop.left.op x).symm }⟩
  invFun ψ := ⟨fun V f ↦ (ψ.val.app (op (Over.mk f.unop))).hom, by
    intro V W f g x
    let k : Over.mk (g.unop ≫ f.unop) ⟶ Over.mk f.unop := Over.homMk g.unop
    exact (naturality_apply ψ.val k.op x).symm⟩
  left_inv φ := by
    apply InternalHom.naturalFamilies_ext
    intro V f x
    rfl
  right_inv ψ := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    cases V.unop
    rfl

@[simp] theorem schemeModuleInternalHomSectionsOverEquiv_apply (U : X.Opens)
    (φ : Γ(schemeModuleInternalHom M N, U)) {V : X.Opens} (h : V ≤ U)
    (x : Γ(M, V)) :
    moduleMorphismOverOnOpen U (schemeModuleInternalHomSectionsOverEquiv M N U φ) h x =
      φ.1 (homOfLE h).op x := rfl

set_option backward.isDefEq.respectTransparency false in
/-- View internal Hom sections over an open as morphisms on the actual open subscheme. -/
def schemeModuleInternalHomSectionsRestrictEquiv (M N : X.Modules) (U : X.Opens) :
    Γ(schemeModuleInternalHom M N, U) ≃ (M.restrict U.ι ⟶ N.restrict U.ι) :=
  (schemeModuleInternalHomSectionsOverEquiv M N U).trans {
    toFun φ := (Scheme.Modules.overFunctorEquiv U).inv.app M ≫
      (Scheme.Modules.overEquiv U).functor.map φ ≫ (Scheme.Modules.overFunctorEquiv U).hom.app N
    invFun := moduleMorphismOver U
    left_inv φ := by
      apply (Scheme.Modules.overEquiv U).functor.map_injective
      simp [moduleMorphismOver]
    right_inv ψ := by simp [moduleMorphismOver] }

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem schemeModuleInternalHomSectionsRestrictEquiv_apply (U : X.Opens)
    (φ : Γ(schemeModuleInternalHom M N, U)) {V : X.Opens} (h : V ≤ U)
    (x : Γ(M, V)) :
    moduleMorphismOnOpen U (schemeModuleInternalHomSectionsRestrictEquiv M N U φ) h x =
      φ.1 (homOfLE h).op x := by
  let e := schemeModuleInternalHomSectionsRestrictEquiv M N U
  let e₀ := schemeModuleInternalHomSectionsOverEquiv M N U
  have hφ : moduleMorphismOver U (e φ) = e₀ φ :=
    (e₀.apply_symm_apply _).symm.trans (congrArg e₀ (e.symm_apply_apply φ))
  exact congrArg (fun f ↦ moduleMorphismOverOnOpen U f h x) hφ

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of an internal Hom section at the whole domain of the section. -/
def schemeModuleInternalHomSectionEval (M N : X.Modules) (U : X.Opens) :
    Γ(schemeModuleInternalHom M N, U) →ₗ[Γ(X, U)] (Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U)) where
  toFun φ := φ.1 (𝟙 (op U))
  map_add' φ η := rfl
  map_smul' r φ := by
    apply LinearMap.ext
    intro x
    change X.presheaf.map (𝟙 (op U)) r • φ.1 (𝟙 (op U)) x = r • φ.1 (𝟙 (op U)) x
    have hr : X.presheaf.map (𝟙 (op U)) r = r :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (X.presheaf.map_id (op U))) r
    exact congrArg (fun t : Γ(X, U) ↦ t • φ.1 (𝟙 (op U)) x) hr

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem schemeModuleInternalHomSectionEval_precomp (ψ : P ⟶ M) (U : X.Opens)
    (φ : Γ(schemeModuleInternalHom M N, U)) :
    schemeModuleInternalHomSectionEval P N U ((schemeModuleInternalHomPrecomp ψ).app U φ) =
      (schemeModuleInternalHomSectionEval M N U φ).comp
        (show Γ(P, U) →ₗ[Γ(X, U)] Γ(M, U) from (ψ.val.app (op U)).hom) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Global internal Hom sections identify with morphisms on the original scheme. -/
def schemeModuleInternalHomSectionsTopEquiv (M N : X.Modules) :
    Γ(schemeModuleInternalHom M N, ⊤) ≃ (M ⟶ N) where
  toFun φ := ⟨{
    app U := ModuleCat.ofHom (φ.1 (homOfLE (show U.unop ≤ ⊤ from le_top)).op)
    naturality {U V} f := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change φ.1 (homOfLE (show V.unop ≤ ⊤ from le_top)).op (M.val.map f x) =
        N.val.map f (φ.1 (homOfLE (show U.unop ≤ ⊤ from le_top)).op x)
      exact (InternalHom.congr_app φ (Subsingleton.elim _ _) _).trans
        (φ.2 (homOfLE (show U.unop ≤ ⊤ from le_top)).op f x).symm }⟩
  invFun ψ := ⟨fun U _ ↦ (ψ.val.app U).hom, by
    intro U V f g x
    exact (naturality_apply ψ.val g x).symm⟩
  left_inv φ := by
    apply InternalHom.naturalFamilies_ext
    intro U f x
    exact InternalHom.congr_app φ (Subsingleton.elim _ _) x
  right_inv ψ := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem specModuleSectionMap_bijective {R : CommRingCat.{u}} (M N : (Spec R).Modules)
    [M.IsQuasicoherent] :
    Function.Bijective (fun f : M ⟶ N ↦ f.val.app (op ⊤)) := by
  let F := moduleSpecΓFunctor (R := R)
  let A := tilde.adjunction (R := R)
  let c := asIso M.fromTildeΓ
  let e : (M ⟶ N) ≃ ((tilde.functor R).obj (F.obj M) ⟶ N) := {
    toFun f := c.hom ≫ f
    invFun f := c.inv ≫ f
    left_inv f := by simp
    right_inv f := by simp }
  have hF : Function.Bijective (F.map (X := M) (Y := N)) := by
    convert (e.trans (A.homEquiv (F.obj M) N)).bijective using 1
    funext f
    change F.map f = A.homEquiv _ N (A.counit.app M ≫ f)
    have hid : A.homEquiv (F.obj M) M (A.counit.app M) = 𝟙 (F.obj M) :=
      (congrArg (A.homEquiv (F.obj M) M) (A.homEquiv_symm_id M).symm).trans
        ((A.homEquiv (F.obj M) M).apply_symm_apply _)
    rw [A.homEquiv_naturality_right]
    exact (Category.id_comp _).symm.trans (congrArg (fun g ↦ g ≫ F.map f) hid.symm)
  let ρ := ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom
  constructor
  · intro f g h
    exact hF.1 (congrArg ρ.map h)
  · intro g
    obtain ⟨f, hf⟩ := hF.2 (ρ.map g)
    exact ⟨f, ρ.map_injective hf⟩

set_option backward.isDefEq.respectTransparency false in
/-- On an affine scheme, evaluation identifies internal Hom global sections
with maps of section modules whenever the source is quasicoherent. -/
def specModuleInternalHomSectionEquiv {R : CommRingCat.{u}} (M N : (Spec R).Modules)
    [M.IsQuasicoherent] :
    Γ(schemeModuleInternalHom M N, ⊤) ≃ₗ[Γ(Spec R, ⊤)] (Γ(M, ⊤) →ₗ[Γ(Spec R, ⊤)] Γ(N, ⊤)) := by
  apply LinearEquiv.ofBijective (schemeModuleInternalHomSectionEval M N ⊤)
  let e := schemeModuleInternalHomSectionsTopEquiv M N
  let f (φ : Γ(schemeModuleInternalHom M N, ⊤)) : Γ(M, ⊤) →ₗ[Γ(Spec R, ⊤)] Γ(N, ⊤) :=
    ((e φ).val.app (op ⊤)).hom
  have hf : Function.Bijective f :=
    ModuleCat.homEquiv.bijective.comp ((specModuleSectionMap_bijective M N).comp e.bijective)
  have hrefl : (schemeModuleInternalHomSectionEval M N ⊤ : Γ(schemeModuleInternalHom M N, ⊤) → _) = f := by
    funext φ
    change φ.1 (𝟙 _) = φ.1 (homOfLE (show (⊤ : (Spec R).Opens) ≤ ⊤ from le_top)).op
    exact congrArg (fun k : op (⊤ : (Spec R).Opens) ⟶ op ⊤ ↦ φ.1 k) (Subsingleton.elim _ _)
  exact hrefl.symm ▸ hf

@[simp] theorem specModuleInternalHomSectionEquiv_apply {R : CommRingCat.{u}} (M N : (Spec R).Modules)
    [M.IsQuasicoherent] (φ : Γ(schemeModuleInternalHom M N, ⊤)) :
    specModuleInternalHomSectionEquiv M N φ = schemeModuleInternalHomSectionEval M N ⊤ φ := rfl

end QtSelection.Geometry.Canonical
