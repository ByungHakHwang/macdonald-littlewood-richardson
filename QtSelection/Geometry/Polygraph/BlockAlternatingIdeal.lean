import QtSelection.Algebra.IdealPowersGenerators
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.AlternatingIdeal
import QtSelection.Geometry.Polygraph.BlockAlternationEvaluation

/-!
# Alternating ideal powers from block-alternating polygraph functions
-/

noncomputable section

open MvPolynomial

universe u

namespace QtSelection.Geometry.Polygraph

open QtSelection.Geometry.MonomialChart.Atlas

variable (K : Type u) [Field K] [CharZero K] (n d : ℕ)

private abbrev blockOrderedLabel (_ : Type u) (n : ℕ) := OrderedLabel.{u} n

local notation "L" => blockOrderedLabel K n
local notation "B" => OrderedRing K L
local notation "A" => CoordinateRing K L (Fin d × L)
local notation "G" => (Fin d → Equiv.Perm L)
local notation "J" => orderedAlternatingIdeal K n
local notation "e" => identityBlockRestriction K L (Fin d)
local notation "o" => originalCoordinates K L (Fin d × L)
local notation "bcoord" => blockCoordinates K L (Fin d)

/-- The ideal obtained by evaluation of the block-alternating functions on
the assignment listing each original label once per block. -/
def blockAlternatingImage : Ideal B where
  carrier := {p | ∃ a : A, IsBlockAlternating K L (Fin d) a ∧ e a = p}
  zero_mem' := ⟨0, fun _ ↦ by rw [map_zero, zsmul_zero], map_zero _⟩
  add_mem' := by
    rintro p q ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a + b, ?_, map_add _ _ _⟩
    intro w
    rw [map_add, ha w, hb w, zsmul_add]
  smul_mem' c p := by
    rintro ⟨a, ha, rfl⟩
    refine ⟨o c * a, ?_, ?_⟩
    · intro w
      rw [map_mul, relabelAdded_originalCoordinates, ha w]
      simp only [zsmul_eq_mul]
      ac_rfl
    · rw [map_mul]
      exact congrArg (· * e a) (DFunLike.congr_fun (restrict_originalCoordinates K L (Fin d × L) Prod.snd) c)

omit [CharZero K] in
private theorem blockProduct_isBlockAlternating (p : Fin d → B)
    (hp : ∀ b (σ : Equiv.Perm L), orderedPolynomialRelabel K σ (p b) = Equiv.Perm.sign σ • p b) :
    IsBlockAlternating K L (Fin d) (∏ b, bcoord b (p b)) := by
  intro w
  rw [map_prod]
  calc
    _ = ∏ b, ((Equiv.Perm.sign (w b) : ℤˣ) : ℤ) • bcoord b (p b) := by
      apply Finset.prod_congr rfl
      intro b _
      rw [show relabelAdded K L (Fin d × L) (blockLabelMap L (Fin d) w) (bcoord b (p b)) =
          bcoord b (orderedPolynomialRelabel K (w b) (p b)) from
          DFunLike.congr_fun (relabelAdded_blockCoordinates K L (Fin d) w b) (p b),
        hp b, Units.smul_def, map_zsmul]
    _ = _ := by
      simp only [blockLabelSign, zsmul_eq_mul, Int.cast_prod, Finset.prod_mul_distrib]

private theorem orderedPolynomialAlternation_mem_ideal (p : B) :
    orderedPolynomialAlternation K p ∈ J := by
  rw [orderedAlternatingIdeal_eq_span_alternants]
  induction p using MvPolynomial.induction_on' with
  | monomial x r =>
    rw [orderedPolynomialAlternation_monomial]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
  | add p q hp hq =>
    simpa only [orderedPolynomialAlternation, map_add, smul_add, Finset.sum_add_distrib] using
      Ideal.add_mem _ hp hq

private theorem restrict_blockAlternation_mem_pow (a : A) :
    e (blockAlternation K L (Fin d) a) ∈ J ^ d := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on' with
  | monomial x r =>
    rw [ambientMonomial_factor_blocks, blockAlternation_restrict_product K L (Fin d)]
    apply Ideal.mul_mem_left
    rw [← show Ideal.span (J : Set B) = J from Submodule.span_eq J,
      QtSelection.Algebra.span_pow_eq_span_fin_prod]
    exact Ideal.subset_span ⟨_, fun _ ↦ orderedPolynomialAlternation_mem_ideal K n _, rfl⟩
  | add p q hp hq =>
    simpa only [map_add, blockAlternation, zsmul_add, Finset.sum_add_distrib] using
      Ideal.add_mem _ hp hq

/-- On the identity section, the block-alternating functions have image
exactly the indicated power of the actual ordered alternating ideal. -/
theorem blockAlternatingImage_eq_orderedAlternatingIdeal_pow :
    blockAlternatingImage K n d = J ^ d := by
  apply le_antisymm
  · rintro p ⟨a, ha, rfl⟩
    have h := restrict_blockAlternation_mem_pow K n d a
    rw [blockAlternation_of_isBlockAlternating K L (Fin d) ha, map_nsmul] at h
    let c : K := Fintype.card G
    have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hm := Ideal.mul_mem_left (J ^ d) (C c⁻¹) h
    change C c⁻¹ * Fintype.card G • e a ∈ J ^ d at hm
    rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast C, ← map_mul, inv_mul_cancel₀ hc,
      map_one, one_mul] at hm
    exact hm
  · rw [orderedAlternatingIdeal, QtSelection.Algebra.span_pow_eq_span_fin_prod]
    apply Ideal.span_le.mpr
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨∏ b, bcoord b (p b), blockProduct_isBlockAlternating K n d p hp, ?_⟩
    rw [map_prod]
    exact Finset.prod_congr rfl (fun b _ ↦ identityBlockRestriction_blockCoordinates K L (Fin d) b _)

end QtSelection.Geometry.Polygraph
