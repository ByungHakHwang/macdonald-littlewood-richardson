import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.AlternantLocalization
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.AlternantRatios
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.AlternatingIdeal

/-!
# Affine blowup charts of the alternating ideal
-/

noncomputable section

open MvPolynomial

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart

variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "B" => OrderedCoordinateRing K n
local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "A" => reducedOrderedChartRing K D
local notation "δ" => orderedPolynomialAlternant K (ferrersWords D)
local notation "f" => reducedOrderedChartOrderedHom K D
local notation "Q" => Localization.Away δ
local notation "Q'" => Localization.Away (f δ)
local notation "j" => (algebraMap A Q')

private def ferrersPower : Submonoid.powers δ := ⟨δ, ⟨1, pow_one δ⟩⟩

/-- An ordered polynomial divided by the distinguished Ferrers alternant. -/
def orderedAlternantFraction (p : B) : Q :=
  algebraMap B Q p * IsLocalization.mk' Q 1 (ferrersPower K D)

private theorem orderedAlternantFraction_eq_mk' (p : B) :
    orderedAlternantFraction K D p = IsLocalization.mk' Q p (ferrersPower K D) :=
  (IsLocalization.mk'_eq_mul_mk'_one p _).symm

/-- The affine blowup algebra of the alternating ideal in the chart of the
distinguished Ferrers alternant. -/
def orderedAlternatingBlowupChart : Subalgebra B Q :=
  Algebra.adjoin B (orderedAlternantFraction K D '' (orderedAlternatingIdeal K n : Set B))

private def determinantRatios : Subalgebra B Q :=
  Algebra.adjoin B (Set.range fun w : OrderedLabel.{u} n → ℕ × ℕ ↦
    orderedAlternantFraction K D (orderedPolynomialAlternant K w))

section Generators

variable [CharZero K]

private theorem orderedAlternatingBlowupChart_eq_determinantRatios :
    orderedAlternatingBlowupChart K D = determinantRatios K D := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨p, hp, rfl⟩
    let φ : B →ₗ[B] Q :=
      { toFun := orderedAlternantFraction K D
        map_add' := by
          intro p q
          simp only [orderedAlternantFraction, map_add, add_mul]
        map_smul' := by
          intro a p
          simp only [orderedAlternantFraction, smul_eq_mul, Algebra.smul_def, map_mul, mul_assoc, RingHom.id_apply] }
    let J := (determinantRatios K D).toSubmodule.comap φ
    have hJ : Submodule.span B (Set.range (orderedPolynomialAlternant (n := n) K)) ≤ J := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w, rfl⟩
      exact Algebra.subset_adjoin ⟨w, rfl⟩
    apply hJ
    rw [orderedAlternatingIdeal_eq_span_alternants] at hp
    exact hp
  · apply Algebra.adjoin_le
    rintro _ ⟨w, rfl⟩
    exact Algebra.subset_adjoin ⟨orderedPolynomialAlternant K w,
      Ideal.subset_span (orderedPolynomialRelabel_alternant K w), rfl⟩

end Generators

variable [Algebra ℚ K] [IsAlgClosed K] (hn : 0 < n)

/-- The actual reduced isospectral chart maps into the localized ordered
point polynomial ring. -/
def reducedOrderedChartToAlternantLocalization : A →+* Q :=
  (orderedAlternantLocalizationEquiv (K := K) (D := D) hn).symm.toRingHom.comp j

local notation "ι" => reducedOrderedChartToAlternantLocalization K D hn

omit [IsAlgClosed K] in
@[simp]
theorem reducedOrderedChartToAlternantLocalization_ordered (p : B) :
    ι (f p) = algebraMap B Q p := by
  apply (orderedAlternantLocalizationEquiv (K := K) (D := D) hn).injective
  change (orderedAlternantLocalizationEquiv hn)
      ((orderedAlternantLocalizationEquiv hn).symm (j (f p))) =
    (orderedAlternantLocalizationEquiv hn) (algebraMap B Q p)
  rw [RingEquiv.apply_symm_apply, orderedAlternantLocalizationEquiv_apply_algebraMap]

/-- The distinguished Ferrers alternant is nonzero on the ordered chart. -/
theorem reducedOrderedChartFerrersAlternant_ne_zero (hn : 0 < n) : f δ ≠ 0 := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let : IsDomain Chart := ferrersChart_isDomain_of_isIntegral K D hn
  rw [← reducedOrderedChartVandermonde_eq_alternant K D hn]
  intro hz
  exact one_ne_zero (reducedOrderedChartVandermonde_faithful_of_domain_grid K D hn
    (show (1 : Chart) • reducedOrderedChartVandermonde K D hn =
      (0 : Chart) • reducedOrderedChartVandermonde K D hn by rw [hz, smul_zero, smul_zero]))

/-- The distinguished Ferrers alternant is a nonzero ordered polynomial. -/
theorem orderedPolynomialFerrersAlternant_ne_zero (hn : 0 < n) : δ ≠ 0 := by
  intro hz
  exact reducedOrderedChartFerrersAlternant_ne_zero K D hn (by rw [hz, map_zero])

theorem reducedOrderedChartToAlternantLocalization_injective : Function.Injective ι := by
  let : IsDomain A := reducedOrderedChartRing_isDomain K hn D
  exact (orderedAlternantLocalizationEquiv hn).symm.injective.comp
    (IsLocalization.injective Q' (powers_le_nonZeroDivisors_of_noZeroDivisors
      (reducedOrderedChartFerrersAlternant_ne_zero K D hn)))

omit [IsAlgClosed K] in
/-- A denominator-cleared chart identity becomes the same fraction in the
original ordered point ring. -/
theorem reducedOrderedChartToAlternantLocalization_eq_fraction {p : B} {a : A}
    (ha : f δ * a = f p) : ι a = orderedAlternantFraction K D p := by
  rw [orderedAlternantFraction_eq_mk']
  apply (IsLocalization.eq_mk'_iff_mul_eq (M := Submonoid.powers δ)).mpr
  change ι a * algebraMap B Q δ = algebraMap B Q p
  rw [← reducedOrderedChartToAlternantLocalization_ordered K D hn δ,
    ← reducedOrderedChartToAlternantLocalization_ordered K D hn p, ← map_mul, mul_comm, ha]

/-- The image of the actual reduced isospectral chart is exactly the
affine blowup algebra of the alternating ideal. -/
theorem reducedOrderedChartToAlternantLocalization_range :
    (ι).range = (orderedAlternatingBlowupChart K D).toSubring := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  rw [orderedAlternatingBlowupChart_eq_determinantRatios]
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    apply reducedOrderedChart_image_mem_subring ι (determinantRatios K D).toSubring
    · intro p
      rw [reducedOrderedChartToAlternantLocalization_ordered]
      exact (determinantRatios K D).algebraMap_mem p
    · intro v
      have h := reducedOrderedChartVandermonde_mul_generator K D hn v
      rw [reducedOrderedChartVandermonde_eq_alternant K D hn] at h
      rw [reducedOrderedChartToAlternantLocalization_eq_fraction K D hn h]
      exact Algebra.subset_adjoin ⟨_, rfl⟩
  · let R : Subalgebra B Q :=
      { (ι).range with algebraMap_mem' := fun p ↦
          ⟨f p, reducedOrderedChartToAlternantLocalization_ordered K D hn p⟩ }
    change determinantRatios K D ≤ R
    apply Algebra.adjoin_le
    rintro _ ⟨w, rfl⟩
    obtain ⟨a, ha, _⟩ := reducedOrderedChart_polynomialAlternant_existsUnique_ratio K D hn w
    refine ⟨algebraMap Chart A a, reducedOrderedChartToAlternantLocalization_eq_fraction K D hn ?_⟩
    rw [← reducedOrderedChartVandermonde_eq_alternant K D hn, ha, Algebra.smul_def, mul_comm]

/-- Every actual reduced ordered Ferrers chart is the corresponding
affine blowup chart of the alternating ideal in the ordered point space. -/
def reducedOrderedChartAlternatingBlowupEquiv : A ≃+* orderedAlternatingBlowupChart K D :=
  RingEquiv.ofBijective ((ι).codRestrict (orderedAlternatingBlowupChart K D).toSubring fun a ↦
    (reducedOrderedChartToAlternantLocalization_range K D hn).le (RingHom.mem_range_self ι a))
    ⟨fun _ _ h ↦ reducedOrderedChartToAlternantLocalization_injective K D hn (congrArg Subtype.val h),
     fun ⟨a, ha⟩ ↦ by
      obtain ⟨b, hb⟩ := (reducedOrderedChartToAlternantLocalization_range K D hn).ge ha
      exact ⟨b, Subtype.ext hb⟩⟩

@[simp]
theorem reducedOrderedChartAlternatingBlowupEquiv_ordered (p : B) :
    reducedOrderedChartAlternatingBlowupEquiv K D hn (f p) =
      algebraMap B (orderedAlternatingBlowupChart K D) p :=
  Subtype.ext (reducedOrderedChartToAlternantLocalization_ordered K D hn p)

end QtSelection.Geometry.MonomialChart.Atlas
