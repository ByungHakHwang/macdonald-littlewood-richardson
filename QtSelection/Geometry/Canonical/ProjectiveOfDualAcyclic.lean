import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Flatness from concentration of the derived affine dual

For a finite module of finite projective dimension over a Noetherian
ring, vanishing of its positive Ext groups with values in the ring
forces projectivity. The proof splits a finite projective syzygy by
extending each coordinate of its embedding in a finite free module.
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian Module

namespace QtSelection.Geometry.Canonical

universe u

variable (R : Type u) [CommRing R]
local notation "R₀" => ModuleCat.of R R

private theorem split_of_projective_kernel_of_ext_one {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) [Projective S.X₁] [Module.Finite R S.X₁] [Projective S.X₂]
    (hExt : Subsingleton (Ext S.X₃ R₀ 1)) : Projective S.X₃ := by
  have extend (g : S.X₁ →ₗ[R] R) : ∃ g' : S.X₂ →ₗ[R] R, g'.comp S.f.hom = g := by
    let f := ModuleCat.ofHom g
    let x : Ext S.X₁ R₀ 0 := Ext.mk₀ f
    have hz : hS.extClass.comp x (by decide : 1 + 0 = 1) = 0 := hExt.elim _ _
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS R₀ x (by decide) hz
    let q := Ext.homEquiv₀ y
    refine ⟨q.hom, ?_⟩
    have hq : Ext.mk₀ (S.f ≫ q) = Ext.mk₀ f := by
      rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
      exact hy
    exact ModuleCat.hom_ext_iff.mp (Ext.homEquiv₀.symm.injective hq)
  obtain ⟨k, p, j, -, -, hpj⟩ := Module.Finite.exists_comp_eq_id_of_projective R S.X₁
  choose g hg using fun i : Fin k ↦ extend ((LinearMap.proj i).comp j)
  let r : S.X₂ →ₗ[R] S.X₁ := p.comp (LinearMap.pi g)
  have hrf : r.comp S.f.hom = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have hx : (LinearMap.pi g) (S.f.hom x) = j x := by
      funext i
      exact LinearMap.congr_fun (hg i) x
    change p ((LinearMap.pi g) (S.f.hom x)) = x
    rw [hx]
    exact LinearMap.congr_fun hpj x
  let s := ShortComplex.Splitting.ofExactOfRetraction S hS.exact (ModuleCat.ofHom r)
    (ModuleCat.hom_ext hrf) hS.epi_g
  exact (show Retract S.X₃ S.X₂ from ⟨s.s, S.g, s.s_g⟩).projective

variable [IsNoetherianRing R]

/-- For finite modules of finite projective dimension, an affine derived
dual concentrated in degree zero implies projectivity. -/
theorem projective_of_ext_dual_acyclic (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ)
    (hDim : HasProjectiveDimensionLE M n)
    (hExt : ∀ i : ℕ, Subsingleton (Ext M R₀ (i + 1))) : Projective M := by
  induction n generalizing M with
  | zero => exact (projective_iff_hasProjectiveDimensionLE_zero M).mpr hDim
  | succ n ih =>
    obtain ⟨P, _, _, hFree, hFinite, f, hf⟩ := Module.exists_finite_presentation R M
    let S := f.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hf
    let : Module.Free R S.X₂ := hFree
    let : Module.Finite R S.X₂ := hFinite
    let : Projective S.X₂ := inferInstance
    let : Module.Finite R S.X₁ := Module.Finite.of_injective S.f.hom
      ((ModuleCat.mono_iff_injective S.f).mp hS.mono_f)
    have hKDim : HasProjectiveDimensionLE S.X₁ n :=
      (hS.hasProjectiveDimensionLT_X₃_iff n (inferInstance : Projective S.X₂)).mp hDim
    have hKExt (i : ℕ) : Subsingleton (Ext S.X₁ R₀ (i + 1)) := by
      have hzero (x : Ext S.X₁ R₀ (i + 1)) : x = 0 := by
        have hn : 1 + (i + 1) = (i + 1) + 1 := by omega
        have hz : hS.extClass.comp x hn = 0 := (hExt (i + 1)).elim _ _
        obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS R₀ x hn hz
        rw [Ext.eq_zero_of_projective y, Ext.comp_zero] at hy
        exact hy.symm
      exact ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩
    let : Projective S.X₁ := ih S.X₁ hKDim hKExt
    exact split_of_projective_kernel_of_ext_one R hS (hExt 0)

end QtSelection.Geometry.Canonical
