import QtSelection.Geometry.Canonical.ProjectiveNegativeSections
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Upstream.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafHomogeneousRatios

/-!
# Native negative-twist fractions on singleton coordinate charts
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory HomogeneousLocalization ProjSpaceCech
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.GlueOfCocycle
open AlgebraicCurves.Cohomology.Cech.Proofs
open OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] GradedModule.acg GradedModule.modR GradedModule.Frac.setoid
  GradedModule.sec.instAddCommGroup GradedModule.sec.instModule MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (n d e : ℕ) (i : Fin (n + 1))

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "A" => MvPolynomial (Fin (n + 1)) R
local notation "P" => projectiveSpace R n
local notation "X" => (MvPolynomial.X : Fin (n + 1) → A)
local notation "D" => GradedModule.FD R n (-(d : ℤ))
local notation "F" => GradedModule.free R n
local notation "U" => coordinateIntersection R n {i}

/-- A degree minus d fraction with a singleton denominator has the usual
coefficient in the standard local frame. -/
theorem negativeTwistingCoefficientEquiv_singleton_ratio
    (p : 𝒜 e) (q : (D).Frac {i}) (hnum : (q.num : A) = p.val)
    (hden : q.denExp i = d + e) :
    (show Γ(P, U) from
      negativeTwistingCoefficientEquiv R n d i (Finset.mem_singleton_self i)
        (GradedModule.sec.mk D {i} q)) =
      rO (coordinateIntersection_le_standardOpen R n (Finset.mem_singleton_self i))
        (homogeneousRatioSection R n e p i) := by
  let hi := Finset.mem_singleton_self i
  let z := negativeShiftRaiseFrac R n d i q
  have hCoeff : (show Γ(P, U) from negativeTwistingCoefficientEquiv R n d i hi
        (GradedModule.sec.mk D {i} q)) = unitFreeFractionEquiv R n {i} ⟨i, hi⟩
          (GradedModule.sec.mk F {i} z) :=
    congrArg (unitFreeFractionEquiv R n {i} ⟨i, hi⟩)
      (negativeShiftCoordinateEquiv_apply_mk R n d i hi q)
  rw [hCoeff]
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  rw [unitFreeFractionEquiv_apply_mk_val R n {i} ⟨i, hi⟩ z x]
  let x' : standardOpen R n i := ⟨x.val, coordinateIntersection_le_standardOpen R n hi x.property⟩
  let hp : p.val ∈ 𝒜 (e • 1) := by simpa only [nsmul_eq_mul, Nat.cast_id, mul_one] using p.property
  let t := Away.mk 𝒜 (X_mem_one R n i) e p.val hp
  change _ = (((ProjectiveSpectrum.Proj.awayToSection 𝒜 (X i)) t).val x').val
  erw [ProjectiveSpectrum.Proj.awayToSection_apply]
  conv_rhs =>
    rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk', ← Localization.mk_eq_mk']
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  have hProd : (∏ j, X j ^ z.denExp j) = X i ^ (d + e) := by
    calc
      _ = X i ^ q.denExp i := Finset.prod_eq_single i (fun j _ hj ↦ by
        change X j ^ q.denExp j = 1
        rw [q.hden j (by simpa only [Finset.mem_singleton] using hj), pow_zero])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)
      _ = _ := congrArg (X i ^ ·) hden
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, one_mul]
  let numerator : A := z.num
  have hzNum : numerator = X i ^ d * p.val :=
    congrArg (fun a : A ↦ X i ^ d * a) hnum
  change X i ^ e * numerator = (∏ j, X j ^ z.denExp j) * p.val
  rw [hzNum, hProd, pow_add]
  ring


/-- In the native twist the corresponding fraction is the normalized
coefficient times the restriction of the standard frame. -/
theorem negativeTwistingSectionEquivAt_singleton_ratio
    (p : 𝒜 e) (q : (D).Frac {i}) (hnum : (q.num : A) = p.val)
    (hden : q.denExp i = d + e) :
    negativeTwistingSectionEquivAt R n d i (Finset.mem_singleton_self i)
        (GradedModule.sec.mk D {i} q) =
      rO (coordinateIntersection_le_standardOpen R n (Finset.mem_singleton_self i))
          (homogeneousRatioSection R n e p i) •
        (negativeTwistingSheaf R n d).presheaf.map
          (homOfLE (coordinateIntersection_le_standardOpen R n (Finset.mem_singleton_self i))).op
          (glueFrame (negativeTwistingCocycle R n d) (ULift.up i)) := by
  let h := coordinateIntersection_le_standardOpen R n (Finset.mem_singleton_self i)
  change (show Γ(P, U) from negativeTwistingCoefficientEquiv R n d i
    (Finset.mem_singleton_self i) (GradedModule.sec.mk D {i} q)) •
      (negativeTwistingSheaf R n d).presheaf.map (homOfLE h).op
        (glueFrame (negativeTwistingCocycle R n d) (ULift.up i)) = _
  rw [negativeTwistingCoefficientEquiv_singleton_ratio R n d e i p q hnum hden]

end QtSelection.Geometry.Canonical.ProjectiveSpace
