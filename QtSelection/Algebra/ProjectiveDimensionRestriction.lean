module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.RingTheory.Regular.ProjectiveDimension
public import Mathlib.RingTheory.LocalRing.Module

/-!
# Projective dimension under restriction to the base ring

A finite resolution over a Noetherian local algebra gives a finite
resolution over the base when the algebra has finite projective
dimension as a base module.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QtSelection.Algebra

universe u

variable {R : Type u} [CommRing R]

private theorem hasProjectiveDimensionLE_finPi (M : ModuleCat.{u} R) (d : ℕ)
    [HasProjectiveDimensionLE M d] (m : ℕ) :
    HasProjectiveDimensionLE (ModuleCat.of R (Fin m → M)) d := by
  induction m with
  | zero =>
    have hZ : IsZero (ModuleCat.of R (Fin 0 → M)) :=
      ModuleCat.isZero_iff_subsingleton.mpr inferInstance
    let : HasProjectiveDimensionLT (ModuleCat.of R (Fin 0 → M)) 0 := hZ.hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ 0 (d + 1) (Nat.zero_le _)
  | succ m ih =>
    let N := ModuleCat.of R (Fin m → M)
    have hN : HasProjectiveDimensionLE N d := ih
    let e : M ⊞ N ≅ ModuleCat.of R (Fin (m + 1) → M) :=
      ModuleCat.biprodIsoProd M N ≪≫ (Fin.consLinearEquiv R (fun _ : Fin (m + 1) ↦ M)).toModuleIso
    exact hasProjectiveDimensionLT_of_iso e (d + 1)

/-- Restriction of scalars along a map to a Noetherian local algebra
increases a finite projective dimension bound by at most the bound for
the algebra as a module over the base. -/
theorem hasProjectiveDimensionLE_restrictScalars_of_local {A : Type u} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] (f : R →+* A)
    (d : ℕ) [HasProjectiveDimensionLE ((ModuleCat.restrictScalars f).obj (ModuleCat.of A A)) d]
    (M : ModuleCat.{u} A) [Module.Finite A M] (n : ℕ) [HasProjectiveDimensionLE M n] :
    HasProjectiveDimensionLE ((ModuleCat.restrictScalars f).obj M) (n + d) := by
  let F := ModuleCat.restrictScalars f
  let : F.Additive := F.additive_of_preserves_binary_products
  have hFree (N : ModuleCat.{u} A) [Module.Finite A N] [Module.Free A N] :
      HasProjectiveDimensionLE (F.obj N) d := by
    let b := Module.finBasis A N
    let T := F.obj (ModuleCat.of A A)
    let h := hasProjectiveDimensionLE_finPi T d (Module.finrank A N)
    let e : F.obj (ModuleCat.of A (Fin (Module.finrank A N) → A)) ≅ F.obj N :=
      F.mapIso b.equivFun.symm.toModuleIso
    let : HasProjectiveDimensionLE (F.obj (ModuleCat.of A (Fin (Module.finrank A N) → A))) d := h
    exact hasProjectiveDimensionLT_of_iso e (d + 1)
  induction n generalizing M with
  | zero =>
    let : Projective M := (projective_iff_hasProjectiveDimensionLE_zero M).mpr inferInstance
    let : Module.Projective A M := M.projective_of_module_projective
    let : Module.Free A M := Module.free_of_flat_of_isLocalRing
    simpa only [Nat.zero_add] using hFree M
  | succ n ih =>
    obtain ⟨_, _, _, _, _, q, hq⟩ := Module.exists_finite_presentation A M
    let S := q.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hq
    have hProj : Projective S.X₂ := inferInstance
    let : HasProjectiveDimensionLE S.X₁ n :=
      (hS.hasProjectiveDimensionLT_X₃_iff n hProj).mp ‹HasProjectiveDimensionLE M (n + 1)›
    have hK : HasProjectiveDimensionLE (F.obj S.X₁) (n + d) := ih S.X₁
    let : HasProjectiveDimensionLE (F.obj S.X₂) d := hFree S.X₂
    have hQ : HasProjectiveDimensionLT (F.obj S.X₂) ((n + d + 1) + 1) :=
      hasProjectiveDimensionLT_of_ge _ (d + 1) _ (by omega)
    have h := (hS.map_of_exact F).hasProjectiveDimensionLT_X₃ (n + d + 1) hK hQ
    change HasProjectiveDimensionLT (F.obj M) (n + 1 + d + 1)
    rw [show n + 1 + d + 1 = n + d + 1 + 1 by omega]
    exact h

end QtSelection.Algebra
