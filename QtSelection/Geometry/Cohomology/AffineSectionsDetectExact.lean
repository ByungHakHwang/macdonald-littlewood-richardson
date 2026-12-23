module

public import QtSelection.Geometry.Cohomology.HigherDirectImageLocalVanishing
public import QtSelection.Upstream.Stacks.AffineModuleLocalization
public import Mathlib.Algebra.Module.LocalizedModule.Exact

/-!
# Affine sections detect exactness of quasicoherent sheaves

On basic opens of an affine open, exactness of the section maps is
preserved by localization. Basic opens from an affine cover refine
every neighborhood, so their section maps detect sheaf exactness.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.QuasicoherentBaseChange

namespace QtSelection.Geometry.Cohomology

universe u v

variable {X : Scheme.{u}} {M N : X.Modules} {U V : X.Opens}

set_option backward.isDefEq.respectTransparency false in
private def appOver (f : M ⟶ N) (h : V ≤ U) :
    letI := moduleOfLE M h
    letI := moduleOfLE N h
    Γ(M, V) →ₗ[Γ(X, U)] Γ(N, V) :=
  letI := moduleOfLE M h
  letI := moduleOfLE N h
  { toFun := f.app V
    map_add' := map_add _
    map_smul' := fun r x ↦ f.app_smul (X.presheaf.map (homOfLE h).op r) x }

set_option backward.isDefEq.respectTransparency false in
private theorem appOver_eq_localizedMap (f : M ⟶ N) (h : V ≤ U) (T : Submonoid Γ(X, U)) :
    letI := moduleOfLE M h
    letI := moduleOfLE N h
    ∀ [IsLocalizedModule T (restrictₗ M h)] [IsLocalizedModule T (restrictₗ N h)],
      appOver f h = IsLocalizedModule.map T (restrictₗ M h) (restrictₗ N h) (f.val.app (op U)).hom := by
  let := moduleOfLE M h
  let := moduleOfLE N h
  intro _ _
  apply IsLocalizedModule.ext T (restrictₗ M h) (IsLocalizedModule.map_units (restrictₗ N h))
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, IsLocalizedModule.map_apply]
  exact PresheafOfModules.naturality_apply f.val (homOfLE h).op x

set_option backward.isDefEq.respectTransparency false in
/-- Exactness of the sections of a quasicoherent short complex on an affine
open passes to its basic opens. -/
theorem schemeModule_exact_app_basicOpen_of_affine (S : ShortComplex X.Modules)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (hU : IsAffineOpen U) (a : Γ(X, U)) (hS : Function.Exact (S.f.app U) (S.g.app U)) :
    Function.Exact (S.f.app (X.basicOpen a)) (S.g.app (X.basicOpen a)) := by
  let h := X.basicOpen_le a
  let := moduleOfLE S.X₁ h
  let := moduleOfLE S.X₂ h
  let := moduleOfLE S.X₃ h
  let := isLocalizedModule_restrictₗ S.X₁ hU a rfl h
  let := isLocalizedModule_restrictₗ S.X₂ hU a rfl h
  let := isLocalizedModule_restrictₗ S.X₃ hU a rfl h
  let T := Submonoid.powers a
  have he := IsLocalizedModule.map_exact T (restrictₗ S.X₁ h) (restrictₗ S.X₂ h) (restrictₗ S.X₃ h)
    (S.f.val.app (op U)).hom (S.g.val.app (op U)).hom hS
  rw [← appOver_eq_localizedMap S.f h T, ← appOver_eq_localizedMap S.g h T] at he
  exact he

set_option backward.isDefEq.respectTransparency false in
/-- Exactness on the sections of every member of an affine open cover
implies exactness of the quasicoherent short complex itself. -/
theorem schemeModule_exact_of_affineCover_sections (S : ShortComplex X.Modules)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    {ι : Type v} (cover : ι → X.Opens) (hAffine : ∀ i, IsAffineOpen (cover i))
    (hCover : ∀ y : X, ∃ i, y ∈ cover i)
    (hExact : ∀ i, Function.Exact (S.f.app (cover i)) (S.g.app (cover i))) : S.Exact := by
  let S' : ShortComplex (SheafOfModules.{u} X.ringCatSheaf) := S
  change S'.Exact
  apply (S'.exact_map_iff_of_faithful (SheafOfModules.toSheaf X.ringCatSheaf)).mp
  apply sheaf_exact_of_sections_cofinal
  intro W y hy
  obtain ⟨i, hi⟩ := hCover y
  obtain ⟨a, haW, hya⟩ := (hAffine i).exists_basicOpen_le ⟨y, hy⟩ hi
  refine ⟨X.basicOpen a, haW, hya, ?_⟩
  apply (ShortComplex.ab_exact_iff_function_exact _).mpr
  exact schemeModule_exact_app_basicOpen_of_affine S (hAffine i) a (hExact i)

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of quasicoherent modules is an epimorphism if its section
maps are surjective on an affine open cover. -/
theorem schemeModule_epi_of_affineCover_sections (f : M ⟶ N)
    [M.IsQuasicoherent] [N.IsQuasicoherent]
    {ι : Type v} (cover : ι → X.Opens) (hAffine : ∀ i, IsAffineOpen (cover i))
    (hCover : ∀ y : X, ∃ i, y ∈ cover i)
    (hSurj : ∀ i, Function.Surjective (f.app (cover i))) : Epi f := by
  let S : ShortComplex X.Modules := ShortComplex.mk f (0 : N ⟶ N) (by simp)
  apply (S.exact_iff_epi rfl).mp
  apply schemeModule_exact_of_affineCover_sections S cover hAffine hCover
  intro i
  exact (LinearMap.exact_zero_iff_surjective (N.val.obj (op (cover i))) (f.val.app (op (cover i))).hom).mpr (hSurj i)

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of quasicoherent modules is a monomorphism if its section
maps are injective on an affine open cover. -/
theorem schemeModule_mono_of_affineCover_sections (f : M ⟶ N)
    [M.IsQuasicoherent] [N.IsQuasicoherent]
    {ι : Type v} (cover : ι → X.Opens) (hAffine : ∀ i, IsAffineOpen (cover i))
    (hCover : ∀ y : X, ∃ i, y ∈ cover i)
    (hInj : ∀ i, Function.Injective (f.app (cover i))) : Mono f := by
  let S : ShortComplex X.Modules := ShortComplex.mk (0 : M ⟶ M) f (by simp)
  apply (S.exact_iff_mono rfl).mp
  apply schemeModule_exact_of_affineCover_sections S cover hAffine hCover
  intro i
  exact (LinearMap.exact_zero_iff_injective (M.val.obj (op (cover i))) (f.val.app (op (cover i))).hom).mpr (hInj i)

set_option backward.isDefEq.respectTransparency false in
/-- For morphisms of quasicoherent sheaves, agreement on sections of an
affine open implies agreement on sections of all its basic opens. -/
theorem schemeModule_app_eq_basicOpen_of_affine (f g : M ⟶ N)
    [M.IsQuasicoherent] [N.IsQuasicoherent]
    (hU : IsAffineOpen U) (a : Γ(X, U)) (hfg : f.app U = g.app U) :
    f.app (X.basicOpen a) = g.app (X.basicOpen a) := by
  let h := X.basicOpen_le a
  let := moduleOfLE M h
  let := moduleOfLE N h
  let := isLocalizedModule_restrictₗ M hU a rfl h
  let := isLocalizedModule_restrictₗ N hU a rfl h
  let T := Submonoid.powers a
  have hfg' : (f.val.app (op U)).hom = (g.val.app (op U)).hom := by
    apply LinearMap.ext
    intro x
    exact congrArg (fun k : Γ(M, U) ⟶ Γ(N, U) ↦ k x) hfg
  have hh : appOver f h = appOver g h := by
    rw [appOver_eq_localizedMap f h T, appOver_eq_localizedMap g h T, hfg']
  apply ConcreteCategory.hom_ext
  intro x
  exact LinearMap.congr_fun hh x

set_option backward.isDefEq.respectTransparency false in
/-- Morphisms of quasicoherent modules agree if they agree on the sections
of every member of an affine open cover. -/
theorem schemeModule_hom_ext_of_affineCover_sections (f g : M ⟶ N)
    [M.IsQuasicoherent] [N.IsQuasicoherent]
    {ι : Type v} (cover : ι → X.Opens) (hAffine : ∀ i, IsAffineOpen (cover i))
    (hCover : ∀ y : X, ∃ i, y ∈ cover i)
    (hEq : ∀ i, f.app (cover i) = g.app (cover i)) : f = g := by
  apply Scheme.Modules.hom_ext
  intro W
  apply ConcreteCategory.hom_ext
  intro x
  have hChoice (y : W) : ∃ V : X.Opens, V ≤ W ∧ y.1 ∈ V ∧ f.app V = g.app V := by
    obtain ⟨i, hi⟩ := hCover y.1
    obtain ⟨a, haW, hya⟩ := (hAffine i).exists_basicOpen_le y hi
    exact ⟨X.basicOpen a, haW, hya, schemeModule_app_eq_basicOpen_of_affine f g (hAffine i) a (hEq i)⟩
  choose V hVW hMem hApp using hChoice
  let Q : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨N.presheaf, N.isSheaf⟩
  refine Q.eq_of_locally_eq' V W (fun y ↦ homOfLE (hVW y)) ?_ _ _ ?_
  · intro y hy
    rw [Opens.mem_iSup]
    exact ⟨⟨y, hy⟩, hMem ⟨y, hy⟩⟩
  · intro y
    let p := (homOfLE (hVW y)).op
    have hf := PresheafOfModules.naturality_apply f.val p x
    have hg := PresheafOfModules.naturality_apply g.val p x
    change (f.app (V y)) (M.presheaf.map p x) = N.presheaf.map p (f.app W x) at hf
    change (g.app (V y)) (M.presheaf.map p x) = N.presheaf.map p (g.app W x) at hg
    exact hf.symm.trans ((congrArg (fun k : Γ(M, V y) ⟶ Γ(N, V y) ↦ k (M.presheaf.map p x)) (hApp y)).trans hg)

end QtSelection.Geometry.Cohomology
