import QtSelection.Algebra.Rees.HomogeneousChart
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Flatness of affine blowup charts

Every finite family in the affine chart has representatives with a common
denominator. Its relations therefore come from a single ideal power.
-/

noncomputable section

namespace QtSelection.Algebra.Rees

variable {V R : Type*} [CommRing V] [CommRing R] [IsDomain R] [Algebra V R]
variable (I : Ideal R) (d : R) (hd : d ∈ I) (hne : d ≠ 0)

include hd hne

private theorem chartPowerValue_mem {m : ℕ} (a : (I ^ m : Ideal R)) :
    algebraMap R (Localization.Away d) a * chartInverse d ^ m ∈ chartAlgebra I d := by
  let f := monomial I m a a.2
  let h : f ∈ grading I (m • (1 : ℕ)) := by
    simpa using monomial_mem_grading I m a a.2
  let z := HomogeneousLocalization.Away.mk (grading I) (chartGenerator_mem_grading I d hd) m f h
  have hz : (homogeneousChartEquiv I d hd hne z).val =
      algebraMap R (Localization.Away d) a * chartInverse d ^ m := by
    rw [homogeneousChartEquiv_toLocalization, homogeneousChartEvaluation_mk]
    exact chartEvaluation_monomial I d a.2
  rw [← hz]
  exact (homogeneousChartEquiv I d hd hne z).2

private def chartPowerMap (m : ℕ) : (I ^ m : Ideal R) →ₗ[R] chartAlgebra I d where
  toFun a := ⟨algebraMap R (Localization.Away d) a * chartInverse d ^ m,
    chartPowerValue_mem I d hd hne a⟩
  map_add' a b := by
    apply Subtype.ext
    change algebraMap R _ ((a : R) + b) * _ = _ + _
    rw [map_add, add_mul]
  map_smul' c a := by
    apply Subtype.ext
    change algebraMap R (Localization.Away d) (c * (a : R)) * chartInverse d ^ m =
      c • (algebraMap R (Localization.Away d) a * chartInverse d ^ m)
    rw [Algebra.smul_def, map_mul, mul_assoc]

private theorem chartPowerMap_injective (m : ℕ) :
    Function.Injective (chartPowerMap I d hd hne m) := by
  intro a b h
  apply Subtype.ext
  apply IsLocalization.injective (Localization.Away d) (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  have hu : IsUnit (chartInverse d) := IsUnit.of_mul_eq_one _ (chartInverse_mul_algebraMap d)
  apply (hu.pow m).mul_left_injective
  exact congrArg Subtype.val h

private theorem exists_chartPowerMap_eq (z : chartAlgebra I d) :
    ∃ (m : ℕ) (a : (I ^ m : Ideal R)), chartPowerMap I d hd hne m a = z := by
  obtain ⟨v, rfl⟩ := (homogeneousChartEquiv I d hd hne).surjective z
  obtain ⟨m, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (grading I)
    (chartGenerator_mem_grading I d hd) v
  have ha' : a ∈ grading I m := by simpa using ha
  let b : (I ^ m : Ideal R) := ⟨a.val.coeff m, a.property m⟩
  refine ⟨m, b, Subtype.ext ?_⟩
  change algebraMap R (Localization.Away d) b * chartInverse d ^ m = _
  rw [homogeneousChartEquiv_toLocalization, homogeneousChartEvaluation_mk]
  conv_rhs => rw [← monomial_coeff_eq_of_mem_grading I ha']
  exact (chartEvaluation_monomial I d b.2).symm

private theorem exists_chartPowerMap_eq_of_le {m n : ℕ} (hmn : m ≤ n) (a : (I ^ m : Ideal R)) :
    ∃ b : (I ^ n : Ideal R), chartPowerMap I d hd hne n b = chartPowerMap I d hd hne m a := by
  have hpow : I ^ n = I ^ m * I ^ (n - m) := by rw [← pow_add, Nat.add_sub_of_le hmn]
  let b : (I ^ n : Ideal R) := ⟨a * d ^ (n - m),
    hpow.symm ▸ Ideal.mul_mem_mul a.2 (Ideal.pow_mem_pow hd _)⟩
  refine ⟨b, Subtype.ext ?_⟩
  change algebraMap R (Localization.Away d) ((a : R) * d ^ (n - m)) * chartInverse d ^ n =
      algebraMap R (Localization.Away d) a * chartInverse d ^ m
  have hpow' : chartInverse d ^ n = chartInverse d ^ (n - m) * chartInverse d ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmn]
  have hcancel : algebraMap R (Localization.Away d) d ^ (n - m) * chartInverse d ^ (n - m) = 1 := by
    rw [← mul_pow, mul_comm (algebraMap R (Localization.Away d) d),
      chartInverse_mul_algebraMap, one_pow]
  rw [map_mul, map_pow, hpow']
  calc
    _ = (algebraMap R (Localization.Away d) d ^ (n - m) * chartInverse d ^ (n - m)) *
        (algebraMap R (Localization.Away d) a * chartInverse d ^ m) := by ac_rfl
    _ = _ := by rw [hcancel, one_mul]

/-- If every power of an ideal is flat over the coefficient ring, then so
is its affine blowup chart at any nonzero element of the ideal. -/
theorem flat_chartAlgebra_of_flat_powers (hflat : ∀ m : ℕ, Module.Flat V ↥(I ^ m : Ideal R)) :
    Module.Flat V (chartAlgebra I d) := by
  have hflat' (m : ℕ) : Module.Flat V ↥(I ^ m : Ideal R) := hflat m
  apply Module.Flat.of_forall_isTrivialRelation
  intro l f x hx
  choose n a ha using fun i ↦ exists_chartPowerMap_eq I d hd hne (x i)
  let m := Finset.univ.sup n
  have hn (i : Fin l) : n i ≤ m := Finset.le_sup (Finset.mem_univ i)
  choose b hb using fun i ↦ exists_chartPowerMap_eq_of_le I d hd hne (hn i) (a i)
  let φ := (chartPowerMap I d hd hne m).restrictScalars V
  have hφ (i : Fin l) : φ (b i) = x i := (hb i).trans (ha i)
  have hrel : ∑ i, f i • b i = 0 := by
    apply chartPowerMap_injective I d hd hne m
    change φ _ = φ _
    simpa only [map_sum, map_smul, hφ, map_zero] using hx
  obtain ⟨k, c, y, hby, hfc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  refine ⟨k, c, φ ∘ y, fun i ↦ ?_, hfc⟩
  rw [← hφ, hby, map_sum]
  simp only [map_smul, Function.comp_apply]

end QtSelection.Algebra.Rees
