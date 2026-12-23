import QtSelection.Geometry.Character.OrderedAlternantLocalizationBaseChange

/-!
# Coefficient extension of actual reduced ordered Ferrers charts

The reduced ordered chart sits in its alternant localization. Its ordered
polynomials and its multiplication-matrix generators have images that
commute with change of the ground field.
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable (k : Type u) [Field k] [CharZero k] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "A" => reducedOrderedChartRing k D
local notation "B" => OrderedCoordinateRing k n
local notation "Chart" => CoordinateRing k (ferrersWords D)
local notation "δ" => orderedPolynomialAlternant k (ferrersWords D)
local notation "Q" => Localization.Away δ
local notation "f" => reducedOrderedChartOrderedHom k D

/-- The constant-field algebra on the reduced ordered chart is obtained
from the ordered polynomial coordinates. -/
@[instance_reducible] def reducedOrderedChartConstantAlgebra : Algebra k A :=
  ((f).comp MvPolynomial.C).toAlgebra

local instance : Algebra k A := reducedOrderedChartConstantAlgebra k D

omit [CharZero k] in
theorem reducedOrderedChart_algebraMap_eq_orderedConstant (x : k) :
    algebraMap k A x = f (MvPolynomial.C x) := rfl

private theorem orderedPolynomialFerrersAlternant_ne_zero_of_charZero (hn : 0 < n) : δ ≠ 0 := by
  intro h
  have h' := congrArg (MvPolynomial.map (algebraMap k (AlgebraicClosure k))) h
  rw [map_zero, orderedPolynomialAlternant_map] at h'
  exact orderedPolynomialFerrersAlternant_ne_zero (AlgebraicClosure k) D hn h'

/-- The alternant localization gives an embedding over the constant field
for any characteristic-zero ground field. -/
def reducedOrderedChartLocalizationEmbedding (hn : 0 < n) : A →ₐ[k] Q where
  __ := reducedOrderedChartToAlternantLocalization k D hn
  commutes' c := by
    change reducedOrderedChartToAlternantLocalization k D hn (algebraMap k A c) =
      algebraMap k Q c
    rw [reducedOrderedChart_algebraMap_eq_orderedConstant,
      reducedOrderedChartToAlternantLocalization_ordered]
    rfl

theorem reducedOrderedChartLocalizationEmbedding_injective (hn : 0 < n) :
    Function.Injective (reducedOrderedChartLocalizationEmbedding k D hn) := by
  let : IsDomain A := reducedOrderedChartRing_isDomain k hn D
  have h : f δ ≠ 0 := fun hz ↦ orderedPolynomialFerrersAlternant_ne_zero_of_charZero k D hn
    ((reducedOrderedChartOrderedHom_injective k D hn) (hz.trans (map_zero f).symm))
  exact (orderedAlternantLocalizationEquiv (K := k) (D := D) hn).symm.injective.comp
    (IsLocalization.injective (Localization.Away (f δ)) (powers_le_nonZeroDivisors_of_noZeroDivisors h))

private def generatorWord (v : Variable (OrderedLabel.{u} n)) : OrderedLabel.{u} n → ℕ × ℕ :=
  Function.update (ferrersWords D) (alternantGeneratorWord D v).1 (alternantGeneratorWord D v).2

private def reducedGenerator (v : Variable (OrderedLabel.{u} n)) : A :=
  algebraMap Chart A (Ideal.Quotient.mk (equationIdeal k (ferrersWords D)) (X v))

private theorem reducedOrderedChartLocalizationEmbedding_generator (hn : 0 < n)
    (v : Variable (OrderedLabel.{u} n)) :
    reducedOrderedChartLocalizationEmbedding k D hn (reducedGenerator k D v) =
      orderedAlternantFraction k D (orderedPolynomialAlternant k (generatorWord D v)) := by
  apply reducedOrderedChartToAlternantLocalization_eq_fraction k D hn
  rw [← reducedOrderedChartVandermonde_eq_alternant k D hn]
  exact reducedOrderedChartVandermonde_mul_generator k D hn v

variable (K : Type u) [Field K] [CharZero K] [Algebra k K]

local notation "A'" => reducedOrderedChartRing K D
local notation "B'" => OrderedCoordinateRing K n
local notation "Q'" => Localization.Away (orderedPolynomialAlternant K (ferrersWords D))
local notation "i₀" => reducedOrderedChartLocalizationEmbedding k D
local notation "i₁" => reducedOrderedChartLocalizationEmbedding K D
local notation "f'" => reducedOrderedChartOrderedHom K D
local notation "φ" => orderedAlternantLocalizationBaseChange k K (ferrersWords D)

private def extendedChartEmbedding (hn : 0 < n) : K ⊗[k] A →ₐ[K] Q' :=
  (φ).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id K K) (i₀ hn))

omit [CharZero K] in
private theorem extendedChartEmbedding_injective (hn : 0 < n) :
    Function.Injective (extendedChartEmbedding k D K hn) := by
  apply (φ).injective.comp
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := K) (i₀ hn).toLinearMap
    (reducedOrderedChartLocalizationEmbedding_injective k D hn)

private theorem extendedChartEmbedding_tmul_ordered (hn : 0 < n) (a : K) (p : B) :
    extendedChartEmbedding k D K hn (a ⊗ₜ[k] f p) =
      a • i₁ hn (f' (MvPolynomial.map (algebraMap k K) p)) := by
  change φ (a ⊗ₜ[k] reducedOrderedChartToAlternantLocalization k D hn (f p)) =
    a • reducedOrderedChartToAlternantLocalization K D hn (f' (MvPolynomial.map (algebraMap k K) p))
  rw [reducedOrderedChartToAlternantLocalization_ordered, reducedOrderedChartToAlternantLocalization_ordered,
    orderedAlternantLocalizationBaseChange_tmul]

private theorem extendedChartEmbedding_tmul_generator (hn : 0 < n) (a : K)
    (v : Variable (OrderedLabel.{u} n)) :
    extendedChartEmbedding k D K hn (a ⊗ₜ[k] reducedGenerator k D v) =
      a • i₁ hn (reducedGenerator K D v) := by
  change φ (a ⊗ₜ[k] i₀ hn (reducedGenerator k D v)) = _
  rw [reducedOrderedChartLocalizationEmbedding_generator,
    reducedOrderedChartLocalizationEmbedding_generator,
    orderedAlternantLocalizationBaseChange_tmul_fraction, orderedPolynomialAlternant_map]

private theorem extendedChartEmbedding_range_le (hn : 0 < n) :
    (extendedChartEmbedding k D K hn).range ≤ (i₁ hn).range := by
  rintro _ ⟨x, rfl⟩
  let j := extendedChartEmbedding k D K hn
  let j₀ : A →ₐ[k] Q' := (j.restrictScalars k).comp Algebra.TensorProduct.includeRight
  let H := (i₁ hn).range
  have h (x : A) : j₀ x ∈ H := by
    apply reducedOrderedChart_image_mem_subring (K := k) (D := D) j₀.toRingHom H.toSubring ?_ ?_ x
    · intro p
      change j (1 ⊗ₜ[k] f p) ∈ H
      rw [extendedChartEmbedding_tmul_ordered, one_smul]
      exact ⟨_, rfl⟩
    · intro v
      change j (1 ⊗ₜ[k] reducedGenerator k D v) ∈ H
      rw [extendedChartEmbedding_tmul_generator, one_smul]
      exact ⟨_, rfl⟩
  change j x ∈ H
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul]
    exact H.smul_mem (h b) a
  | add x y hx hy => exact map_add j x y ▸ H.add_mem hx hy

private theorem le_extendedChartEmbedding_range (hn : 0 < n) :
    (i₁ hn).range ≤ (extendedChartEmbedding k D K hn).range := by
  rintro _ ⟨x, rfl⟩
  let j := extendedChartEmbedding k D K hn
  let H := j.range
  have hOrd (p : B') : i₁ hn (f' p) ∈ H := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      change i₁ hn (algebraMap K A' c) ∈ H
      rw [(i₁ hn).commutes]
      exact H.algebraMap_mem c
    | add p q hp hq => simpa only [map_add] using H.add_mem hp hq
    | mul_X p i hp =>
      have hx : i₁ hn (f' (X i)) ∈ H := by
        refine ⟨(1 : K) ⊗ₜ[k] f (X i), ?_⟩
        exact (extendedChartEmbedding_tmul_ordered k D K hn 1 (X i)).trans (by rw [one_smul, map_X])
      simpa only [map_mul] using H.mul_mem hp hx
  apply reducedOrderedChart_image_mem_subring (K := K) (D := D) (i₁ hn).toRingHom H.toSubring hOrd ?_ x
  intro v
  exact ⟨(1 : K) ⊗ₜ[k] reducedGenerator k D v,
    (extendedChartEmbedding_tmul_generator k D K hn 1 v).trans (one_smul K _)⟩

private theorem extendedChartEmbedding_range (hn : 0 < n) :
    (extendedChartEmbedding k D K hn).range = (i₁ hn).range :=
  le_antisymm (extendedChartEmbedding_range_le k D K hn) (le_extendedChartEmbedding_range k D K hn)

/-- The actual reduced ordered chart commutes with scalar extension. -/
def reducedOrderedChartCoefficientEquiv (hn : 0 < n) : K ⊗[k] A ≃ₐ[K] A' :=
  (AlgEquiv.ofInjective (extendedChartEmbedding k D K hn) (extendedChartEmbedding_injective k D K hn)).trans
    ((Subalgebra.equivOfEq _ _ (extendedChartEmbedding_range k D K hn)).trans
      (AlgEquiv.ofInjective (i₁ hn) (reducedOrderedChartLocalizationEmbedding_injective K D hn)).symm)

private theorem reducedOrderedChartCoefficientEquiv_apply_embedding (hn : 0 < n) (x : K ⊗[k] A) :
    i₁ hn (reducedOrderedChartCoefficientEquiv k D K hn x) = extendedChartEmbedding k D K hn x := by
  let e₁ := AlgEquiv.ofInjective (i₁ hn) (reducedOrderedChartLocalizationEmbedding_injective K D hn)
  exact congrArg Subtype.val (e₁.apply_symm_apply _)

theorem reducedOrderedChartCoefficientEquiv_tmul_ordered (hn : 0 < n) (a : K) (p : B) :
    reducedOrderedChartCoefficientEquiv k D K hn (a ⊗ₜ[k] f p) =
      a • f' (MvPolynomial.map (algebraMap k K) p) := by
  apply reducedOrderedChartLocalizationEmbedding_injective K D hn
  rw [reducedOrderedChartCoefficientEquiv_apply_embedding, map_smul]
  exact extendedChartEmbedding_tmul_ordered k D K hn a p

theorem reducedOrderedChartCoefficientEquiv_tmul_generator (hn : 0 < n) (a : K)
    (v : Variable (OrderedLabel.{u} n)) :
    reducedOrderedChartCoefficientEquiv k D K hn (a ⊗ₜ[k] reducedGenerator k D v) =
      a • reducedGenerator K D v := by
  apply reducedOrderedChartLocalizationEmbedding_injective K D hn
  rw [reducedOrderedChartCoefficientEquiv_apply_embedding, map_smul]
  exact extendedChartEmbedding_tmul_generator k D K hn a v

end QtSelection.Geometry.MonomialChart.Atlas
