import QtSelection.Geometry.Cohomology.SchemeLinearPushforwardCohomology

/-!
# The algebra action on actual global sections

A global regular function acts on every scheme module by restriction and
multiplication. For the structure sheaf this recovers ordinary multiplication
under its base-linear section comparison, including after direct image.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.Modules

namespace QtSelection.Geometry.Cohomology

universe u

variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication on a scheme module by a global regular function. -/
def schemeModuleGlobalScalar (M : X.Modules) (a : Γ(X, ⊤)) : M ⟶ M where
  val.app V := ModuleCat.ofHom
    (X.presheaf.map V.unop.leTop.op a •
      (LinearMap.id : Γ(M, V.unop) →ₗ[Γ(X, V.unop)] Γ(M, V.unop)))
  val.naturality {U V} k := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let y : Γ(M, U.unop) := x
    change X.presheaf.map V.unop.leTop.op a • (show Γ(M, V.unop) from M.presheaf.map k y) =
      M.presheaf.map k (X.presheaf.map U.unop.leTop.op a • y)
    have h : U.unop.leTop.op ≫ k = V.unop.leTop.op := Subsingleton.elim _ _
    have ha := congrArg (fun v : op (⊤ : X.Opens) ⟶ V ↦ X.presheaf.map v a) h
    rw [X.presheaf.map_comp, CommRingCat.comp_apply] at ha
    exact (congrArg (fun r : Γ(X, V.unop) ↦
      r • (show Γ(M, V.unop) from M.presheaf.map k y)) ha.symm).trans
        (M.map_smul k.unop (X.presheaf.map U.unop.leTop.op a) y).symm

@[simp]
theorem schemeModuleGlobalScalar_app (M : X.Modules) (a : Γ(X, ⊤)) (V : X.Opens)
    (x : Γ(M, V)) :
    (schemeModuleGlobalScalar M a).app V x = X.presheaf.map V.leTop.op a • x := rfl

@[simp]
theorem schemeModuleGlobalScalar_appTop (M : X.Modules) (a : Γ(X, ⊤))
    (x : Γ(M, ⊤)) : (schemeModuleGlobalScalar M a).app ⊤ x = a • x := by
  rw [schemeModuleGlobalScalar_app]
  have hh : (⊤ : X.Opens).leTop.op = 𝟙 _ := Subsingleton.elim _ _
  rw [hh, X.presheaf.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication by a global regular function commutes with every module morphism. -/
@[reassoc]
theorem schemeModuleGlobalScalar_naturality {M N : X.Modules} (φ : M ⟶ N) (a : Γ(X, ⊤)) :
    φ ≫ schemeModuleGlobalScalar N a = schemeModuleGlobalScalar M a ≫ φ := by
  apply Scheme.Modules.hom_ext
  intro V
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  simpa only [Hom.comp_app, ConcreteCategory.comp_apply, schemeModuleGlobalScalar_app] using
    (φ.app_smul (X.presheaf.map V.leTop.op a) x).symm

set_option backward.isDefEq.respectTransparency false in
/-- Global functions act by a ring homomorphism on an actual scheme module. -/
def schemeModuleGlobalScalarRingHom (M : X.Modules) : Γ(X, ⊤) →+* End M where
  toFun a := End.of (schemeModuleGlobalScalar M a)
  map_one' := by
    apply End.homEquiv.injective
    apply Scheme.Modules.hom_ext
    intro V
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    simp
  map_mul' a b := by
    apply End.homEquiv.injective
    apply Scheme.Modules.hom_ext
    intro V
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    simp [mul_smul]
    exact smul_comm _ _ _
  map_zero' := by
    apply End.homEquiv.injective
    apply Scheme.Modules.hom_ext
    intro V
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    simp
  map_add' a b := by
    apply End.homEquiv.injective
    apply Scheme.Modules.hom_ext
    intro V
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    simp [add_smul]

@[simp]
theorem schemeModuleGlobalScalarRingHom_asHom (M : X.Modules) (a : Γ(X, ⊤)) :
    (schemeModuleGlobalScalarRingHom M a).asHom = schemeModuleGlobalScalar M a := rfl

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (f : X ⟶ Spec (.of R))

set_option backward.isDefEq.respectTransparency false in
/-- The global structural coefficient acts as the prescribed base scalar on every open. -/
theorem schemeModuleGlobalScalar_base_app (M : X.Modules) (V : X.Opens) (r : R) (x : Γ(M, V)) :
    (schemeModuleGlobalScalar M (f.constToPresheaf.app (op ⊤) r)).app V x =
      f.constToPresheaf.app (op V) r • x := by
  rw [schemeModuleGlobalScalar_app]
  have h := f.constToPresheaf.naturality V.leTop.op
  have hr := (congrArg (fun k : CommRingCat.of R ⟶ Γ(X, V) ↦ k r) h).symm
  exact congrArg (fun a : Γ(X, V) ↦ a • x) hr

set_option backward.isDefEq.respectTransparency false in
/-- The base scalar on a source module still acts by the structural coefficient on its
actual direct image. -/
theorem schemeModuleGlobalScalar_pushforward_base_app (g : Y ⟶ X) (M : Y.Modules)
    (V : X.Opens) (r : R) (x : Γ((Scheme.Modules.pushforward g).obj M, V)) :
    ((Scheme.Modules.pushforward g).map
      (schemeModuleGlobalScalar M ((g ≫ f).constToPresheaf.app (op ⊤) r))).app V x =
        f.constToPresheaf.app (op V) r • x := by
  let y : Γ(M, g ⁻¹ᵁ V) := x
  change (schemeModuleGlobalScalar M ((g ≫ f).constToPresheaf.app (op ⊤) r)).app (g ⁻¹ᵁ V) y =
    (g.app V (f.constToPresheaf.app (op V) r)) • y
  rw [schemeModuleGlobalScalar_base_app, schemeConstToPresheaf_preimage]

/-- The same action through a direct image that is a composite of two direct images. -/
theorem schemeModuleGlobalScalar_pushforward_comp_base_app {Z : Scheme.{u}} (h : Z ⟶ Y) (g : Y ⟶ X)
    (M : Z.Modules) (V : X.Opens) (r : R)
    (x : Γ((Scheme.Modules.pushforward h ⋙ Scheme.Modules.pushforward g).obj M, V)) :
    ((Scheme.Modules.pushforward h ⋙ Scheme.Modules.pushforward g).map
      (schemeModuleGlobalScalar M (((h ≫ g) ≫ f).constToPresheaf.app (op ⊤) r))).app V x =
        f.constToPresheaf.app (op V) r • x :=
  schemeModuleGlobalScalar_pushforward_base_app f (h ≫ g) M V r x

local notation "O" => SheafOfModules.unit X.ringCatSheaf

set_option backward.isDefEq.respectTransparency false in
/-- The base-linear sections of the structure module are the regular functions
with the action given by the chosen structure morphism. -/
def schemeStructureSectionsLinearEquiv (V : X.Opens) :
    letI := f.sectionsAlgebra V
    (schemeLinearSections f V).obj O ≃ₗ[R] Γ(X, V) := by
  letI := f.sectionsAlgebra V
  let M := (schemeLinearSections f V).obj O
  let e : M ≃ₗ[R] Γ(X, V) :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e

local notation "Oᵧ" => SheafOfModules.unit Y.ringCatSheaf

/-- An algebra isomorphism with regular functions identifies global sections of the
actual direct image of the structure module with that algebra. -/
def schemePushforwardStructureGlobalSectionsIso (g : Y ⟶ X)
    (e : letI := (g ≫ f).sectionsAlgebra (⊤ : Y.Opens); A ≃ₐ[R] Γ(Y, ⊤)) :
    (schemeLinearSections f ⊤).obj ((Scheme.Modules.pushforward g).obj Oᵧ) ≅ ModuleCat.of R A := by
  letI := (g ≫ f).sectionsAlgebra (⊤ : Y.Opens)
  exact (schemeLinearGlobalSectionsPushforwardIso f g).app Oᵧ ≪≫
    (schemeStructureSectionsLinearEquiv (g ≫ f) ⊤).toModuleIso ≪≫ e.symm.toLinearEquiv.toModuleIso

set_option backward.isDefEq.respectTransparency false in
/-- Under the global section identification with an algebra, the actual direct image
endomorphism from multiplying by a regular function acts by multiplication in that algebra. -/
theorem schemePushforwardStructureGlobalSectionsIso_mul (g : Y ⟶ X)
    (e : letI := (g ≫ f).sectionsAlgebra (⊤ : Y.Opens); A ≃ₐ[R] Γ(Y, ⊤))
    (a : A) (x : (schemeLinearSections f ⊤).obj ((Scheme.Modules.pushforward g).obj Oᵧ)) :
    (schemePushforwardStructureGlobalSectionsIso f g e).hom
      ((schemeLinearSections f ⊤).map
        ((Scheme.Modules.pushforward g).map (schemeModuleGlobalScalar Oᵧ (e a))) x) =
      a * (schemePushforwardStructureGlobalSectionsIso f g e).hom x := by
  let _ := (g ≫ f).sectionsAlgebra (⊤ : Y.Opens)
  let y : Γ(Y, ⊤) := x
  change e.symm ((schemeModuleGlobalScalar Oᵧ (e a)).app ⊤ y) = a * e.symm y
  rw [schemeModuleGlobalScalar_appTop]
  change e.symm (e a * y) = a * e.symm y
  exact (map_mul e.symm (e a) y).trans (by simp)

end QtSelection.Geometry.Cohomology
