import QtSelection.Algebra.Rees.Evaluation
import QtSelection.Algebra.Rees.Grading
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-!
# Degree-zero localization of the Rees algebra
-/

noncomputable section

namespace QtSelection.Algebra.Rees

open HomogeneousLocalization

variable {R : Type*} [CommRing R] (I : Ideal R) (d : R) (hd : d ∈ I)

/-- The Rees degree-one element associated to the chosen ideal generator. -/
def chartGenerator : reesAlgebra I := monomial I 1 d (by rwa [pow_one])

theorem chartGenerator_mem_grading : chartGenerator I d hd ∈ grading I 1 :=
  monomial_mem_grading I 1 d _

local notation "t" => chartGenerator I d hd
local notation "U" => HomogeneousLocalization.Away (grading I) t
local notation "Q" => Localization.Away d

@[simp]
theorem chartEvaluation_chartGenerator : chartEvaluation I d t = 1 := by
  have h := chartEvaluation_monomial I d (m := 1) (show d ∈ I ^ 1 by rwa [pow_one])
  exact h.trans (by rw [pow_one]; exact chartFraction_self d)

private def localEvaluation : Localization.Away t →+* Q :=
  IsLocalization.Away.lift t (show IsUnit (chartEvaluation I d t) by
    rw [chartEvaluation_chartGenerator]; exact isUnit_one)

private theorem localEvaluation_algebraMap (a : reesAlgebra I) :
    localEvaluation I d hd (algebraMap _ (Localization.Away t) a) = chartEvaluation I d a :=
  IsLocalization.Away.lift_eq _ _ _

/-- Evaluate a homogeneous fraction of degree zero on the affine blowup chart. -/
def homogeneousChartEvaluation : U →+* Q :=
  (localEvaluation I d hd).comp (algebraMap U (Localization.Away t))

theorem homogeneousChartEvaluation_mk (m : ℕ) (a : reesAlgebra I) (ha : a ∈ grading I (m • (1 : ℕ))) :
    homogeneousChartEvaluation I d hd (HomogeneousLocalization.Away.mk (grading I)
      (chartGenerator_mem_grading I d hd) m a ha) = chartEvaluation I d a := by
  let y : Submonoid.powers t := ⟨t ^ m, ⟨m, rfl⟩⟩
  change localEvaluation I d hd (Localization.mk a y) = chartEvaluation I d a
  rw [Localization.mk_eq_mk']
  have h := congrArg (localEvaluation I d hd) (IsLocalization.mk'_spec (Localization.Away t) a y)
  rw [map_mul, localEvaluation_algebraMap, localEvaluation_algebraMap] at h
  change localEvaluation I d hd (IsLocalization.mk' (Localization.Away t) a y) *
    chartEvaluation I d (t ^ m) = chartEvaluation I d a at h
  simpa only [map_pow, chartEvaluation_chartGenerator, one_pow, mul_one] using h

private theorem homogeneousChartEvaluation_map_eq_zero [IsDomain R] (hnd : d ≠ 0) {x : U}
    (h : homogeneousChartEvaluation I d hd x = 0) : x = 0 := by
  obtain ⟨m, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (grading I)
    (chartGenerator_mem_grading I d hd) x
  have ha' : a ∈ grading I m := by simpa [nsmul_eq_mul] using ha
  rw [homogeneousChartEvaluation_mk] at h
  have hval : algebraMap R Q (a.val.coeff m) * chartInverse d ^ m = 0 := by
    have hcoeff := chartEvaluation_monomial I d (a.property m)
    change chartEvaluation I d (monomial I m (a.val.coeff m) (a.property m)) = _ at hcoeff
    rw [monomial_coeff_eq_of_mem_grading I ha'] at hcoeff
    exact hcoeff.symm.trans h
  have hunit : IsUnit (chartInverse d) := IsUnit.of_mul_eq_one _ (chartInverse_mul_algebraMap d)
  have hm := IsLocalization.injective Q (powers_le_nonZeroDivisors_of_noZeroDivisors hnd)
    (a₁ := a.val.coeff m) (a₂ := 0)
  have hz : a.val.coeff m = 0 := hm (by
    rw [map_zero]
    apply (hunit.pow m).mul_left_injective
    change algebraMap R Q (a.val.coeff m) * chartInverse d ^ m = 0 * chartInverse d ^ m
    rw [zero_mul, hval])
  have hzero : a = 0 := by
    apply Subtype.ext
    rw [← monomial_coeff_eq_of_mem_grading I ha', monomial_val, hz, map_zero]
    rfl
  apply HomogeneousLocalization.mk_eq_zero_of_num
  exact Subtype.ext hzero

private theorem homogeneousChartEvaluation_algebraMap_mem_range (r : R) :
    algebraMap R Q r ∈ (homogeneousChartEvaluation I d hd).rangeS := by
  let a := monomial I 0 r (by simp)
  let z : U := HomogeneousLocalization.Away.mk (grading I) (chartGenerator_mem_grading I d hd)
    0 a (monomial_mem_grading I 0 r _)
  refine ⟨z, ?_⟩
  have ha : r ∈ I ^ 0 := by simp
  calc
    _ = chartEvaluation I d a := homogeneousChartEvaluation_mk I d hd 0 a _
    _ = _ := (chartEvaluation_monomial I d ha).trans (by rw [pow_zero, mul_one])

private def homogeneousEvaluationImage (I : Ideal R) (d : R) (hd : d ∈ I) :
    Subalgebra R (Localization.Away d) where
  toSubsemiring := (homogeneousChartEvaluation I d hd).rangeS
  algebraMap_mem' := homogeneousChartEvaluation_algebraMap_mem_range I d hd

private theorem homogeneousEvaluationImage_eq : homogeneousEvaluationImage I d hd = chartAlgebra I d := by
  apply le_antisymm
  · intro r hr
    obtain ⟨x, rfl⟩ := RingHom.mem_rangeS.mp hr
    obtain ⟨m, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (grading I)
      (chartGenerator_mem_grading I d hd) x
    rw [homogeneousChartEvaluation_mk, ← chartEvaluation_range]
    exact ⟨a, rfl⟩
  · apply Algebra.adjoin_le
    rintro _ ⟨r, hr, rfl⟩
    let a := monomial I 1 r (by rwa [pow_one])
    let z : U := HomogeneousLocalization.Away.mk (grading I) (chartGenerator_mem_grading I d hd)
      1 a (monomial_mem_grading I 1 r _)
    refine ⟨z, ?_⟩
    change homogeneousChartEvaluation I d hd z = chartFraction d r
    have ha : r ∈ I ^ 1 := by rwa [pow_one]
    calc
      _ = chartEvaluation I d a := homogeneousChartEvaluation_mk I d hd 1 a _
      _ = _ := (chartEvaluation_monomial I d ha).trans (by rw [pow_one]; rfl)

/-- The degree-zero chart of `Proj (reesAlgebra I)` is the ordinary algebra
generated by the ratios of elements of `I` to the chosen nonzero element. -/
def homogeneousChartEquiv [IsDomain R] (hnd : d ≠ 0) : U ≃+* chartAlgebra I d := by
  let φ : U →+* Q := homogeneousChartEvaluation I d hd
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    exact fun _ ↦ homogeneousChartEvaluation_map_eq_zero I d hd hnd
  let ψ : U →+* chartAlgebra I d := φ.codRestrict (chartAlgebra I d)
    fun a ↦ (homogeneousEvaluationImage_eq I d hd).le (RingHom.mem_rangeS_self φ a)
  refine RingEquiv.ofBijective ψ ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨b, hb⟩ := (homogeneousEvaluationImage_eq I d hd).ge ha
  exact ⟨b, Subtype.ext hb⟩

theorem homogeneousChartEquiv_toLocalization [IsDomain R] (hnd : d ≠ 0) (a : U) :
    (homogeneousChartEquiv I d hd hnd a).val = homogeneousChartEvaluation I d hd a := rfl

end QtSelection.Algebra.Rees
