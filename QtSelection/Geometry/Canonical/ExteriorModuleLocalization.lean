import QtSelection.Geometry.Canonical.ExteriorPresheaf
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localization of exterior powers
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

variable {R A : CommRingCat.{u}} (f : R ⟶ A)
  {M : ModuleCat.{u} R} {N : ModuleCat.{u} A}
  (g : M ⟶ (ModuleCat.restrictScalars f.hom).obj N)

set_option backward.isDefEq.respectTransparency false in
/-- A semilinear localization map induces a localization map on every exterior power. -/
theorem exteriorModuleRestrict_isLocalizedModule (T : Submonoid R) (n : ℕ) :
    letI : Algebra R A := f.hom.toAlgebra
    IsLocalization T A → IsLocalizedModule T g.hom →
      IsLocalizedModule T (exteriorModuleRestrict f g n).hom := by
  let : Algebra R A := f.hom.toAlgebra
  intro hA hg
  let : Module R N := Module.compHom N f.hom
  let : Module R (⋀[A]^n N) := Module.compHom _ f.hom
  let : IsScalarTower R A N := IsScalarTower.of_compHom R A N
  let : IsScalarTower R A (⋀[A]^n N) := IsScalarTower.of_compHom R A _
  let L : M →ₗ[R] N := g.hom
  let : IsLocalizedModule T L := hg
  let h := IsLocalizedModule.isBaseChange T A L
  let e : (⋀[A]^n (A ⊗[R] M)) ≃ₗ[A] (⋀[A]^n N) :=
    ((ModuleCat.exteriorPower.functor A n).mapIso h.equiv.toModuleIso).toLinearEquiv
  let E : A ⊗[R] (⋀[R]^n M) ≃ₗ[A] (⋀[A]^n N) :=
    (QtSelection.Algebra.exteriorPowerBaseChange R A M n).trans e
  let l : (⋀[R]^n M) →ₗ[R] (⋀[A]^n N) :=
    (E.restrictScalars R).toLinearMap.comp (TensorProduct.mk R A (⋀[R]^n M) 1)
  let G : (⋀[R]^n M) →ₗ[R] (⋀[A]^n N) := (exteriorModuleRestrict f g n).hom
  have heq : l = G := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change E ((1 : A) ⊗ₜ[R] exteriorPower.ιMulti R n v) =
      exteriorModuleRestrict f g n (ModuleCat.exteriorPower.mk v)
    rw [exteriorModuleRestrict_mk]
    change e (QtSelection.Algebra.exteriorPowerBaseChange R A M n
      ((1 : A) ⊗ₜ[R] exteriorPower.ιMulti R n v)) = _
    rw [QtSelection.Algebra.exteriorPowerBaseChange_tmul_ιMulti, one_smul]
    change ModuleCat.exteriorPower.map h.equiv.toModuleIso.hom n
      (ModuleCat.exteriorPower.mk (fun i ↦ (1 : A) ⊗ₜ[R] v i)) = _
    rw [ModuleCat.exteriorPower.map_mk]
    congr 1
    funext i
    change h.equiv ((1 : A) ⊗ₜ[R] v i) = _
    rw [h.equiv_tmul, one_smul]
    rfl
  apply (isLocalizedModule_iff_isBaseChange T A G).2
  exact IsBaseChange.of_equiv E (fun x ↦ congr($(heq) x))

private theorem isLocalizedModule_bot_iff {B U V : Type*} [CommRing B] [AddCommGroup U]
    [AddCommGroup V] [Module B U] [Module B V] (L : U →ₗ[B] V) :
    IsLocalizedModule (⊥ : Submonoid B) L ↔ Function.Bijective L := by
  constructor
  · intro h
    constructor
    · intro x y hxy
      obtain ⟨u, hu⟩ := h.exists_of_eq hxy
      have h₁ : (u : B) = 1 := u.property
      simpa only [Submonoid.smul_def, h₁, one_smul] using hu
    · intro y
      obtain ⟨⟨x, u⟩, hx⟩ := IsLocalizedModule.surj (⊥ : Submonoid B) L y
      have h₁ : (u : B) = 1 := u.property
      have hxy : y = L x := by simpa only [Submonoid.smul_def, h₁, one_smul] using hx
      exact ⟨x, hxy.symm⟩
  · intro h
    constructor
    · intro u
      have h₁ : (u : B) = 1 := u.property
      exact h₁.symm ▸ (map_one (algebraMap B (Module.End B V))).symm ▸ isUnit_one
    · intro y
      obtain ⟨x, rfl⟩ := h.surjective y
      exact ⟨(x, 1), one_smul (⊥ : Submonoid B) (L x)⟩
    · intro x y hxy
      exact ⟨1, congrArg (fun z : U ↦ (1 : (⊥ : Submonoid B)) • z) (h.injective hxy)⟩

set_option backward.isDefEq.respectTransparency false in
/-- A bijective semilinear map over a ring isomorphism is bijective on exterior powers. -/
theorem exteriorModuleRestrict_bijective_of_ringIso (n : ℕ) (hf : Function.Bijective f.hom)
    (hg : Function.Bijective g.hom) : Function.Bijective (exteriorModuleRestrict f g n).hom := by
  let : Algebra R A := f.hom.toAlgebra
  have hA : IsLocalization (⊥ : Submonoid R) A := IsLocalization.of_le_isUnit_of_bijective
    (by simp [Algebra.algebraMapSubmonoid]) hf
  exact (isLocalizedModule_bot_iff _).mp
    (exteriorModuleRestrict_isLocalizedModule f g ⊥ n hA ((isLocalizedModule_bot_iff _).mpr hg))

end QtSelection.Geometry.Canonical
