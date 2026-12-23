import QtSelection.Geometry.MonomialTangent.TraceBridge.RegularGauge
import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Restriction of regular exterior forms to a localization

For a free relative cotangent module, a coefficient localization with
injective scalar map is injective on the exterior algebra of relative
Kähler differentials. The map here is the pullback used by the regular trace
form on the Hilbert charts.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.TraceBridge

variable (S R T : Type*) [CommRing S] [CommRing R] [CommRing T]
variable [Algebra S R] [Algebra S T] [Algebra R T] [IsScalarTower S R T]

local notation "ΩR" => KaehlerDifferential S R
local notation "ER" => ExteriorAlgebra R ΩR

/-- The usual pullback of relative exterior forms is the coefficient
inclusion followed by exterior and cotangent base change. -/
theorem kaehlerExteriorPullback_eq_baseChange [Algebra.FormallyEtale R T] :
    kaehlerExteriorPullback S R T =
      (AlgHom.restrictScalars R (ExteriorAlgebra.map
        (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale S R T).toLinearMap)).comp
        (((ExteriorAlgebra.baseChangeEquiv R ΩR T).toAlgHom.restrictScalars R).comp
          Algebra.TensorProduct.includeRight) := by
  apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, kaehlerExteriorPullback_ι,
    AlgHom.comp_apply, AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply,
    AlgEquiv.coe_toAlgHom, ExteriorAlgebra.baseChangeEquiv_apply,
    ExteriorAlgebra.map_apply_ι, LinearEquiv.coe_coe,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul]

/-- A formally étale coefficient extension that is injective on scalars
remains injective on regular exterior forms when the relative cotangent
module is free. -/
theorem kaehlerExteriorPullback_injective_of_formallyEtale
    [Algebra.FormallyEtale R T] [Module.Free R ΩR]
    (h : Function.Injective (algebraMap R T)) :
    Function.Injective (kaehlerExteriorPullback S R T) := by
  classical
  let I := Module.Free.ChooseBasisIndex R ΩR
  let : LinearOrder I := linearOrderOfSTO (WellOrderingRel : I → I → Prop)
  let b := (Module.Free.chooseBasis R ΩR).ExteriorAlgebra
  have hinc : Function.Injective (Algebra.TensorProduct.includeRight : ER →ₐ[R] T ⊗[R] ER) := by
    intro x y hxy
    apply b.repr.injective
    ext i
    have hi := congrArg (fun z ↦ (Algebra.TensorProduct.basis T b).repr z i) hxy
    exact h (by simpa only [Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.basis_repr_tmul, one_smul, Finsupp.mapRange_apply] using hi)
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale S R T
  have he : Function.Injective (ExteriorAlgebra.map e.toLinearMap) :=
    ExteriorAlgebra.map_injective
      ⟨e.symm.toLinearMap, LinearMap.ext fun x ↦ e.symm_apply_apply x⟩
  rw [kaehlerExteriorPullback_eq_baseChange]
  exact he.comp ((ExteriorAlgebra.baseChangeEquiv R ΩR T).injective.comp hinc)

/-- Restriction to a localization is injective on regular exterior forms if
the coefficient localization is injective and the cotangent module is free. -/
theorem kaehlerExteriorPullback_injective_of_isLocalization
    [Module.Free R ΩR] (M : Submonoid R) [IsLocalization M T]
    (h : Function.Injective (algebraMap R T)) :
    Function.Injective (kaehlerExteriorPullback S R T) := by
  let : Algebra.FormallyEtale R T := Algebra.FormallyEtale.of_isLocalization M
  exact kaehlerExteriorPullback_injective_of_formallyEtale S R T h

/-- In degree two the injective restriction is precisely the trace-form
pullback. -/
theorem kaehlerTwoFormPullback_injective_of_isLocalization
    [Module.Free R ΩR] (M : Submonoid R) [IsLocalization M T]
    (h : Function.Injective (algebraMap R T)) :
    Function.Injective (kaehlerTwoFormPullback S R T) := by
  intro x y hxy
  apply Subtype.ext
  exact kaehlerExteriorPullback_injective_of_isLocalization S R T M h
    (congrArg Subtype.val hxy)

end QtSelection.Geometry.TraceBridge
