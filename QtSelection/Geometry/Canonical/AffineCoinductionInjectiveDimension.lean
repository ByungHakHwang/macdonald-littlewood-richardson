import QtSelection.Geometry.Canonical.AffineCoinductionFunctor
import Mathlib.Algebra.Category.ModuleCat.InjectiveDimension
import Mathlib.RingTheory.LocalProperties.InjectiveDimension

/-!
# Injective dimension of the affine relative dual
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Canonical

universe u

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- Coextension along a projective algebra preserves an upper bound on
injective dimension. -/
theorem hasInjectiveDimensionLE_coextendScalars [Module.Projective R A]
    (n : ℕ) (V : ModuleCat.{u} R) [HasInjectiveDimensionLE V n] :
    HasInjectiveDimensionLE
      ((ModuleCat.coextendScalars.{u, u, u} (algebraMap R A)).obj V) n := by
  let F := ModuleCat.coextendScalars.{u, u, u} (algebraMap R A)
  let adj : ModuleCat.restrictScalars.{u, u, u} (algebraMap R A) ⊣ F :=
    ModuleCat.restrictCoextendScalarsAdj (algebraMap R A)
  let : F.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  let : F.PreservesEpimorphisms := coextendScalars_preservesEpimorphisms R A
  let : PreservesLimitsOfSize.{0, 0} F := adj.rightAdjoint_preservesLimits
  let : F.PreservesHomology := F.preservesHomology_of_preservesEpis_and_kernels
  let : PreservesFiniteColimits F := F.preservesFiniteColimits_of_preservesHomology
  change HasInjectiveDimensionLE (F.obj V) n
  induction n generalizing V with
  | zero =>
    let : Injective V := (injective_iff_hasInjectiveDimensionLE_zero V).mpr inferInstance
    exact (injective_iff_hasInjectiveDimensionLE_zero (F.obj V)).mp (F.injective_obj V)
  | succ n ih =>
    rcases (inferInstance : EnoughInjectives (ModuleCat.{u} R)).1 V with ⟨I, inj, f, monof⟩
    let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel f }
    let : HasInjectiveDimensionLE S.X₃ n :=
      (hS.hasInjectiveDimensionLT_X₃_iff n inj).mpr inferInstance
    have hSF := hS.map_of_exact F
    let : Injective I := inj
    exact (hSF.hasInjectiveDimensionLT_X₃_iff n (F.injective_obj I)).mp (ih S.X₃)

/-- A trivialized relative dual over a projective chart algebra transfers
the base injective dimension bound to the algebra's self-module. -/
theorem hasInjectiveDimensionLE_affineAlgebra_self_of_dualEquiv
    [Module.Projective R A] (n : ℕ) [HasInjectiveDimensionLE (ModuleCat.of R R) n]
    (e : A ≃ₗ[A] affineAlgebraDual R A) :
    HasInjectiveDimensionLE (ModuleCat.of A A) n := by
  let : HasInjectiveDimensionLE
      ((ModuleCat.coextendScalars.{u, u, u} (algebraMap R A)).obj (ModuleCat.of R R)) n :=
    hasInjectiveDimensionLE_coextendScalars R A n (ModuleCat.of R R)
  let eSelf : ModuleCat.of A A ≅
      (ModuleCat.coextendScalars.{u, u, u} (algebraMap R A)).obj (ModuleCat.of R R) :=
    e.toModuleIso ≪≫ affineAlgebraDualIsoCoextendScalars R A
  exact hasInjectiveDimensionLT_of_iso eSelf.symm (n + 1)

/-- Localization of the algebra's self-module is the localized ring's
self-module, with the same scalar action. -/
def localizedSelfModuleIso (S : Submonoid A) :
    (ModuleCat.of A A).localizedModule S ≅ ModuleCat.of (Localization S) (Localization S) := by
  let M : ModuleCat.{u} A := ModuleCat.of A A
  let f := M.localizedModuleMkLinearMap S
  let : IsLocalizedModule S f := ModuleCat.localizedModule_isLocalizedModule M S
  let e : M.localizedModule S ≃ₗ[A] Localization S :=
    IsLocalizedModule.linearEquiv S f (Algebra.linearMap A (Localization S))
  exact (e.extendScalarsOfIsLocalization S (Localization S)).toModuleIso

/-- Localizing a Noetherian ring preserves an injective dimension bound
for its self-module. -/
theorem hasInjectiveDimensionLE_localizedSelfModule [IsNoetherianRing A]
    (n : ℕ) [HasInjectiveDimensionLE (ModuleCat.of A A) n] (S : Submonoid A) :
    HasInjectiveDimensionLE (ModuleCat.of (Localization S) (Localization S)) n := by
  let : HasInjectiveDimensionLE ((ModuleCat.of A A).localizedModule S) n :=
    ModuleCat.localizedModule_hasInjectiveDimensionLE n S (ModuleCat.of A A)
  exact hasInjectiveDimensionLT_of_iso (localizedSelfModuleIso A S) (n + 1)

end QtSelection.Geometry.Canonical
