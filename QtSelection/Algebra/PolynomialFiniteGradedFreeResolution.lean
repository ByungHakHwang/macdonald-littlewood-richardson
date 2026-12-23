import QtSelection.Algebra.FiniteGradedFreeResolution
import QtSelection.Algebra.PolynomialGradedLocalFreeness
import QtSelection.Algebra.RegularLocalParameters

/-!
# Finite graded free resolutions for polynomial modules
-/

noncomputable section

open CategoryTheory IsLocalRing RingTheory.Sequence
open scoped TensorProduct

namespace QtSelection.Algebra

universe u

set_option quotPrecheck false

private def extendScalarsLocalizationIso {A : Type u} [CommRing A]
    (S : Submonoid A) (M : ModuleCat.{u} A) :
    (ModuleCat.extendScalars (algebraMap A (Localization S))).obj M ≅
      ModuleCat.of.{u} (Localization S) (LocalizedModule S M) := by
  let T := Localization S
  let B := (ModuleCat.restrictScalars (algebraMap A T)).obj (ModuleCat.of T T)
  let : Module T B := inferInstanceAs (Module T T)
  let : IsScalarTower A T B := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  let e : B ≃ₗ[T] T := LinearEquiv.refl T T
  let eTensor : (B ⊗[A] M) ≃ₗ[T] (T ⊗[A] M) :=
    TensorProduct.AlgebraTensorModule.congr e (LinearEquiv.refl A M)
  change ModuleCat.of.{u} T (B ⊗[A] M) ≅ _
  exact eTensor.toModuleIso ≪≫ (LocalizedModule.equivTensorProduct S M).symm.toModuleIso

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "P" => MvPolynomial (Fin n) R
local notation "Q" => polynomialHomogeneousMaximalIdeal R (Fin n)
local notation "S" => (Q).primeCompl
local notation "T" => Localization.AtPrime Q
local notation "gradeP" => polynomialHomogeneousGrade R (Fin n)

section BaseParameters

variable [IsLocalRing R]

/-- The localization of a finite polynomial module at the homogeneous
maximal ideal has finite projective dimension if the base maximal ideal has regular parameters. -/
theorem exists_hasProjectiveDimensionLE_localizedModule_polynomialHomogeneous_of_regular_parameters
    [IsNoetherianRing R] (rs : List R) (hGen : Ideal.ofList rs = maximalIdeal R) (hReg : IsRegular R rs)
    (M : ModuleCat.{u} P) [Module.Finite P M] :
    ∃ d, HasProjectiveDimensionLE (ModuleCat.of.{u} T (LocalizedModule S M)) d := by
  let N := ModuleCat.of.{u} T (LocalizedModule S M)
  let : Module.Finite T N := inferInstanceAs (Module.Finite (Localization S) (LocalizedModule S M))
  exact exists_hasProjectiveDimensionLE_polynomialHomogeneousLocal_of_regular_parameters R n rs hGen hReg N

/-- In categorical scalar extension form, the localization at the homogeneous
maximal ideal has finite projective dimension under the same hypotheses. -/
theorem exists_hasProjectiveDimensionLE_extendScalars_polynomialHomogeneous_of_regular_parameters
    [IsNoetherianRing R] (rs : List R) (hGen : Ideal.ofList rs = maximalIdeal R) (hReg : IsRegular R rs)
    (M : ModuleCat.{u} P) [Module.Finite P M] :
    ∃ d, HasProjectiveDimensionLE ((ModuleCat.extendScalars (algebraMap P T)).obj M) d := by
  obtain ⟨d, h⟩ :=
    exists_hasProjectiveDimensionLE_localizedModule_polynomialHomogeneous_of_regular_parameters R n rs hGen hReg M
  exact ⟨d, hasProjectiveDimensionLT_of_iso (extendScalarsLocalizationIso S M).symm (d + 1)⟩

private theorem nonempty_homogeneousBasis_of_localized_projective {lower : ℕ}
    (M : FiniteGradedModule gradeP lower)
    (hProjective : Projective ((ModuleCat.extendScalars (algebraMap P T)).obj M.obj)) :
    Nonempty (FiniteGradedModule.HomogeneousBasis M) := by
  let N : ModuleCat.{u} T := ModuleCat.of T (LocalizedModule S M.obj)
  let : Projective N := Projective.of_iso (extendScalarsLocalizationIso S M.obj) hProjective
  let : Module.Projective T (LocalizedModule S M.obj) :=
    (IsProjective.iff_projective _).mpr (show Projective N from inferInstance)
  have hBound (d : ℕ) (hd : d < lower) : M.grade d = ⊥ := by
    apply bot_unique
    intro x hx
    exact AddSubmonoid.mem_bot.mpr (M.eq_zero_of_degree_lt hd hx)
  obtain ⟨k, shift, e, _, hGrade⟩ :=
    exists_shiftedFreeEquiv_of_polynomialHomogeneous_projective (R := R) (ι := Fin n)
      M.grade lower hBound
  exact ⟨FiniteGradedModule.HomogeneousBasis.ofShiftedFreeEquiv shift e
    (fun d x ↦ (hGrade d x).mp)⟩

/-- A finite graded module over the polynomial ring has a bounded graded
free resolution when regular parameters generate the maximal ideal of the base. -/
theorem exists_polynomialFiniteGradedFreeResolution_of_regular_parameters
    [IsNoetherianRing R] (rs : List R) (hGen : Ideal.ofList rs = maximalIdeal R) (hReg : IsRegular R rs)
    {lower : ℕ} (M : FiniteGradedModule gradeP lower) :
    ∃ d, Nonempty (FiniteGradedFreeResolution M d) := by
  obtain ⟨d, hDim⟩ :=
    exists_hasProjectiveDimensionLE_extendScalars_polynomialHomogeneous_of_regular_parameters R n rs hGen hReg M.obj
  let : GradedRing gradeP := {}
  have hFlat : (algebraMap P T).Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ S)
  exact ⟨d, FiniteGradedFreeResolution.nonempty_of_flat_extension (algebraMap P T) hFlat
    (nonempty_homogeneousBasis_of_localized_projective R n) M d hDim⟩

end BaseParameters

/-- The localization of a finite polynomial module at the homogeneous
maximal ideal has finite projective dimension over any regular local base. -/
theorem exists_hasProjectiveDimensionLE_localizedModule_polynomialHomogeneous
    [IsRegularLocalRing R] (M : ModuleCat.{u} P) [Module.Finite P M] :
    ∃ d, HasProjectiveDimensionLE (ModuleCat.of.{u} T (LocalizedModule S M)) d := by
  obtain ⟨rs, hGen, hReg, _⟩ := exists_regular_maximalIdeal_of_isRegularLocalRing (R := R)
  exact exists_hasProjectiveDimensionLE_localizedModule_polynomialHomogeneous_of_regular_parameters R n rs hGen hReg M

/-- Every finite bounded-below graded module over a finite-variable
polynomial ring over a regular local base has a bounded graded free resolution. -/
theorem exists_polynomialFiniteGradedFreeResolution [IsRegularLocalRing R]
    {lower : ℕ} (M : FiniteGradedModule gradeP lower) :
    ∃ d, Nonempty (FiniteGradedFreeResolution M d) := by
  obtain ⟨rs, hGen, hReg, _⟩ := exists_regular_maximalIdeal_of_isRegularLocalRing (R := R)
  exact exists_polynomialFiniteGradedFreeResolution_of_regular_parameters R n rs hGen hReg M

end QtSelection.Algebra
