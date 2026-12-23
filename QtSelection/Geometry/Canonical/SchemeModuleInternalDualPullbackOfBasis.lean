import QtSelection.Algebra.DualProjectiveBaseChange
import QtSelection.Geometry.Canonical.SchemeModuleInternalDualPullback
import QtSelection.Geometry.Canonical.SchemeModuleAdjointPullbackOfBasis
import QtSelection.Geometry.Canonical.SchemeModuleDualHomAffineOpen

/-!
# Detecting internal dual pullback on an affine basis
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

open QtSelection.Algebra

universe u v

private theorem isBaseChange_dual_of_finite_projective {R S P Q : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] [Module S Q] [IsScalarTower R S Q]
    [Module.Finite R P] [Module.Projective R P] {u : P →ₗ[R] Q} (b : IsBaseChange S u) :
    IsBaseChange S b.toDual := by
  let e := (moduleDualBaseChangeProjective R S P).trans b.equiv.symm.dualMap
  refine IsBaseChange.of_equiv e (fun φ ↦ b.algHom_ext _ _ ?_)
  intro x
  change moduleDualBaseChangeProjective R S P (1 ⊗ₜ[R] φ) (b.equiv.symm (u x)) = b.toDual φ (u x)
  simp only [b.equiv_symm_apply, moduleDualBaseChangeProjective_tmul_tmul, one_mul,
    b.toDual_comp_apply]

set_option hygiene false
local notation "L" => Scheme.Modules.pullback f
local notation "A" => Scheme.Modules.pullbackPushforwardAdjunction f
local notation "O[" Z "]" => SheafOfModules.unit (Z).ringCatSheaf
local notation "D" => schemeModuleInternalHom M (O[X])
local notation "D'" => schemeModuleInternalHom ((L).obj M) (O[Y])
local notation "η" => (A).homEquiv (D) (D') (schemeModuleInternalDualPullbackMap f M)
set_option hygiene true

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules) [M.IsQuasicoherent]

variable [((Scheme.Modules.pullback f).obj M).IsQuasicoherent]
  [IsIso (schemeModuleTensorPullbackMap f (schemeModuleInternalHom M
    (SheafOfModules.unit X.ringCatSheaf)) M)]

private theorem schemeModuleInternalDualAdjunctAffineHomBijective (U : X.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))
    (hM : schemeModulePullbackSectionIsBaseChange f M U)
    [Module.Finite Γ(X, U) Γ(M, U)] [Module.Projective Γ(X, U) Γ(M, U)]
    (E : ModuleCat.{u} Γ(Y, f ⁻¹ᵁ U)) :
    Function.Bijective (fun k : (D').val.obj (op (f ⁻¹ᵁ U)) ⟶ E ↦
      (η).val.app (op U) ≫ (ModuleCat.restrictScalars (f.app U).hom).map k) := by
  let V := f ⁻¹ᵁ U
  let R : CommRingCat.{u} := Γ(X, U)
  let S : CommRingCat.{u} := Γ(Y, V)
  let g : R ⟶ S := f.app U
  let M₀ : ModuleCat.{u} R := M.val.obj (op U)
  let M₁ : ModuleCat.{u} S := ((L).obj M).val.obj (op V)
  let D₀ : ModuleCat.{u} R := (D).val.obj (op U)
  let D₁ : ModuleCat.{u} S := (D').val.obj (op V)
  let η₀ : D₀ ⟶ (ModuleCat.restrictScalars g.hom).obj D₁ := (η).val.app (op U)
  let _ : Algebra R S := g.hom.toAlgebra
  let _ : Module R D₁ := Module.compHom D₁ g.hom
  let _ : Module R M₁ := Module.compHom M₁ g.hom
  let _ : IsScalarTower R S D₁ := IsScalarTower.of_compHom R S D₁
  let _ : IsScalarTower R S M₁ := IsScalarTower.of_compHom R S M₁
  let u : M₀ →ₗ[R] M₁ := (schemeModulePullbackSectionHom f M U).hom
  let v : D₀ →ₗ[R] D₁ := η₀.hom
  let e₀ : D₀ ≃ₗ[R] Module.Dual R M₀ := schemeModuleInternalHomAffineOpenEquiv M (O[X]) U hU
  let e₁ : D₁ ≃ₗ[S] Module.Dual S M₁ := schemeModuleInternalHomAffineOpenEquiv ((L).obj M) (O[Y]) V hV
  let _ : Module.Finite R M₀ := inferInstanceAs (Module.Finite Γ(X, U) Γ(M, U))
  let _ : Module.Projective R M₀ := inferInstanceAs (Module.Projective Γ(X, U) Γ(M, U))
  let b : IsBaseChange S u := hM
  have he (φ : D₀) :
      v φ = (schemeModuleInternalDualPullbackMap f M).app V (schemeModulePullbackSectionHom f (D) U φ) := by
    have H := (A).homEquiv_unit (D) (D') (schemeModuleInternalDualPullbackMap f M)
    exact congrArg (fun k : (D) ⟶ (Scheme.Modules.pushforward f).obj (D') ↦ k.app U φ) H
  have hD : (b.toDual).comp e₀.toLinearMap = (e₁.restrictScalars R).toLinearMap.comp v := by
    apply LinearMap.ext
    intro φ
    apply b.algHom_ext
    intro m
    change b.toDual (e₀ φ) (u m) = e₁ (v φ) (u m)
    rw [b.toDual_comp_apply, he]
    exact (schemeModuleInternalDualPullbackMap_eval_unit f M U φ m).symm
  have hb : IsBaseChange S v :=
    (IsBaseChange.iff_of_equiv_comm e₀ e₁ hD).mpr (isBaseChange_dual_of_finite_projective b)
  exact moduleCat_precomp_restrictScalars_bijective_of_isBaseChange g η₀ E hb

/-- The actual internal dual comparison is an isomorphism when on a basis
the source is finite projective and the unit presents its scalar extension. -/
theorem schemeModuleInternalDualPullbackMap_isIso_of_basis {ι : Type v}
    (B : ι → X.Opens) (hBX : Opens.IsBasis (Set.range B))
    (hBY : Opens.IsBasis (Set.range (fun i ↦ f ⁻¹ᵁ B i)))
    (hU : ∀ i, IsAffineOpen (B i)) (hV : ∀ i, IsAffineOpen (f ⁻¹ᵁ B i))
    (hproj : ∀ i, Module.Finite Γ(X, B i) Γ(M, B i) ∧ Module.Projective Γ(X, B i) Γ(M, B i))
    (hM : ∀ i, schemeModulePullbackSectionIsBaseChange f M (B i)) :
    IsIso (schemeModuleInternalDualPullbackMap f M) := by
  have h := schemeModuleAdjointPullback_isIso_of_basis f (η) B hBX hBY (by
    intro i E
    let _ : Module.Finite Γ(X, B i) Γ(M, B i) := (hproj i).1
    let _ : Module.Projective Γ(X, B i) Γ(M, B i) := (hproj i).2
    exact schemeModuleInternalDualAdjunctAffineHomBijective f M (B i) (hU i) (hV i) (hM i) E)
  rwa [Equiv.symm_apply_apply] at h

end QtSelection.Geometry.Canonical
