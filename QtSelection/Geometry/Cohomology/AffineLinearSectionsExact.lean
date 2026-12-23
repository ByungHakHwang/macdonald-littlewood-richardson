import QtSelection.Geometry.Cohomology.SchemeLinearCechDerived

/-!
# Exact base-linear sections on affine opens

Restriction to an affine open followed by the associated module
equivalence sends epimorphisms of quasicoherent sheaves to surjections.
The result is stated in the base-linear section functor used by the
ordered Čech complex.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.Modules

namespace QtSelection.Geometry.Cohomology

universe u

private theorem epi_restrictModuleHom {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    {M N : Y.Modules} (g : M ⟶ N) [Epi g] : Epi ((restrictFunctor j).map g) := by
  let t := restrictFunctorIsoPullback j
  have e : Epi (t.hom.app M ≫ (Scheme.Modules.pullback j).map g) := inferInstance
  have hn := t.hom.naturality g
  rw [← hn] at e
  exact (epi_comp_iff_of_isIso _ (t.hom.app N)).mp e

private theorem surjective_appTop_of_epi_of_quasicoherent {A : CommRingCat.{u}}
    {M N : (Spec A).Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (g : M ⟶ N) [Epi g] :
    Function.Surjective (g.app ⊤) := by
  let G := moduleSpecΓFunctor (R := A)
  let L := tilde.functor A
  let p := G.map g
  let t := (tilde.adjunction (R := A)).counit
  let _ : IsIso (t.app M) := inferInstanceAs (IsIso M.fromTildeΓ)
  let _ : IsIso (t.app N) := inferInstanceAs (IsIso N.fromTildeΓ)
  have e : Epi (t.app M ≫ g) := inferInstance
  have hn : L.map p ≫ t.app N = t.app M ≫ g := t.naturality g
  rw [← hn] at e
  let _ : Epi (L.map p) := (epi_comp_iff_of_isIso _ (t.app N)).mp e
  let _ : Epi p := L.epi_of_epi_map inferInstance
  exact (ModuleCat.epi_iff_surjective p).mp inferInstance

private theorem surjective_app_image_of_restrict {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    {M N : Y.Modules} (g : M ⟶ N) (V : X.Opens)
    (h : Function.Surjective (((restrictFunctor j).map g).app V)) :
    Function.Surjective (g.app (j ''ᵁ V)) := by
  let eM := M.restrictAppIso j V
  let eN := N.restrictAppIso j V
  intro x
  obtain ⟨y, hy⟩ := h (eN.inv x)
  refine ⟨eM.hom y, ?_⟩
  change eN.hom (((restrictFunctor j).map g).app V y) = x
  rw [hy]
  exact congrArg (fun k : Γ(N, j ''ᵁ V) ⟶ Γ(N, j ''ᵁ V) => k x) eN.inv_hom_id

/-- An epimorphism of quasicoherent modules is surjective on sections of any affine open. -/
theorem schemeModule_app_surjective_of_epi_affine {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (g : M ⟶ N) [Epi g]
    (V : X.Opens) (hV : IsAffineOpen V) : Function.Surjective (g.app V) := by
  let j := hV.fromSpec
  let _ : Epi ((restrictFunctor j).map g) := epi_restrictModuleHom j g
  have hs := surjective_appTop_of_epi_of_quasicoherent ((restrictFunctor j).map g)
  have he : j ''ᵁ ⊤ = V := j.image_top_eq_opensRange.trans hV.opensRange_fromSpec
  exact (congrArg (fun W : X.Opens => Function.Surjective (g.app W)) he).mp
    (surjective_app_image_of_restrict j g ⊤ hs)

/-- On an affine open, base-linear sections preserve short exact
sequences of quasicoherent modules. -/
theorem schemeLinearSections_shortExact_of_affine
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    (V : X.Opens) (hV : IsAffineOpen V) (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] :
    (S.map (schemeLinearSections f V)).ShortExact := by
  let G := schemeLinearSections f V
  let _ : PreservesFiniteLimits G := schemeLinearSections_preservesFiniteLimits f V
  let _ : Epi S.g := hS.epi_g
  have hK : IsLimit (KernelFork.ofι (S.map G).f (S.map G).zero) :=
    isLimitForkMapOfIsLimit' G S.zero hS.fIsKernel
  refine ShortComplex.ShortExact.mk' ((S.map G).exact_of_f_is_kernel hK)
    (mono_of_isLimit_fork hK) ?_
  apply (ModuleCat.epi_iff_surjective _).mpr
  exact schemeModule_app_surjective_of_epi_affine S.g V hV

end QtSelection.Geometry.Cohomology
