import QtSelection.Geometry.Column.AxisSwapAlternation
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberRelabel
import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
# Signed alternation after base change of a reduced ordered chart

The signed orbit identity for the ordered chart is preserved by
base change to a field. In particular the evaluation determinant
in the fibre is detected by the transferred determinant functional.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)
variable (K : Type u) [Field K] [Algebra (CoordinateRing S (ferrersWords D)) K] (h : 0 < n)

private abbrev orderedLabelsAt (_ : Type u) (n : ℕ) := OrderedLabel.{u} n

local notation "Labels" => orderedLabelsAt K n
local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing S D
local notation "Fiber" => orderedChartFiberRing S D K
local notation "ρ" => orderedChartFiberLabelRepresentation S D K h
local notation "δ" => reducedOrderedChartVandermonde S D h
local notation "qMap" => orderedChartTautologicalQuotientAlgHom S D h

/-- The evaluation determinant after specialization to a field. -/
def orderedChartFiberVandermonde : Fiber :=
  (1 : K) ⊗ₜ[Chart] δ

/-- The determinant functional specialized to the actual ordered fibre. -/
def orderedChartFiberAlternate (a : Reduced →ₗ[Chart] Chart) : Fiber →ₗ[K] K :=
  Module.Dual.baseChange K a

/-- The signed orbit sum is the evaluation determinant times the descended
functional, also in the actual fibre. -/
theorem orderedChartFiber_signedOrbit_eq_alternate_smul
    (a : Reduced →ₗ[Chart] Chart)
    (ha : a.comp (qMap).toLinearMap = orderedChartAlternate S D) (x : Fiber) :
    (∑ σ : Equiv.Perm Labels, Equiv.Perm.sign σ • ρ σ x) =
      orderedChartFiberAlternate S D K a x • orderedChartFiberVandermonde S D K h := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, smul_add, Finset.sum_add_distrib, hx, hy, add_smul]
  | tmul c y =>
    calc
      _ = c ⊗ₜ[Chart] (∑ σ : Equiv.Perm Labels,
          Equiv.Perm.sign σ • reducedOrderedChartRelabel S D σ y) := by
        rw [TensorProduct.tmul_sum]
        apply Finset.sum_congr rfl
        intro σ _
        change Equiv.Perm.sign σ • Algebra.TensorProduct.map (AlgHom.id K K)
          (reducedOrderedChartRelabel S D σ) (c ⊗ₜ[Chart] y) = _
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Units.smul_def, Units.smul_def]
        exact (map_zsmul (TensorProduct.mk Chart K Reduced c) _ _).symm
      _ = c ⊗ₜ[Chart] (a y • δ) := by
        rw [reducedOrderedChart_signedOrbit_eq_alternate_smul S D h a ha]
      _ = (a y • c) ⊗ₜ[Chart] δ := (TensorProduct.smul_tmul (a y) c δ).symm
      _ = _ := by
        rw [orderedChartFiberAlternate, Module.Dual.baseChange_apply_tmul,
          orderedChartFiberVandermonde, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The specialized determinant is sent to `n!` by the alternating functional
whenever the chart evaluation determinant has faithful scalar multiplication. -/
theorem orderedChartFiberAlternate_vandermonde
    (a : Reduced →ₗ[Chart] Chart)
    (ha : a.comp (qMap).toLinearMap = orderedChartAlternate S D)
    (hV : Function.Injective (fun c : Chart ↦ c • δ)) :
    orderedChartFiberAlternate S D K a (orderedChartFiberVandermonde S D K h) =
      (n.factorial : K) := by
  have he : a δ = (n.factorial : Chart) := by
    apply hV
    change a δ • δ = (n.factorial : Chart) • δ
    rw [← reducedOrderedChart_signedOrbit_eq_alternate_smul S D h a ha δ]
    simp only [reducedOrderedChartRelabel_vandermonde, smul_smul, Int.units_mul_self, one_smul,
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_ulift,
      Fintype.card_fin]
    exact (Nat.cast_smul_eq_nsmul Chart n.factorial (δ : Reduced)).symm
  rw [orderedChartFiberAlternate, orderedChartFiberVandermonde,
    Module.Dual.baseChange_apply_tmul, he, Algebra.smul_def, map_natCast, mul_one]

/-- The specialized determinant transforms by the sign of the label permutation. -/
theorem orderedChartFiberVandermonde_isSign (σ : Equiv.Perm Labels) :
    ρ σ (orderedChartFiberVandermonde S D K h) =
      Equiv.Perm.sign σ • orderedChartFiberVandermonde S D K h := by
  change Algebra.TensorProduct.map (AlgHom.id K K) (reducedOrderedChartRelabel S D σ)
      ((1 : K) ⊗ₜ[Chart] δ) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, reducedOrderedChartRelabel_vandermonde,
    Units.smul_def, Units.smul_def]
  exact map_zsmul (TensorProduct.mk Chart K Reduced 1) _ _

/-- A sign eigenvector is a normalized multiple of the evaluation determinant. -/
theorem orderedChartFiber_eq_smul_vandermonde_of_isSign [CharZero K]
    (a : Reduced →ₗ[Chart] Chart)
    (ha : a.comp (qMap).toLinearMap = orderedChartAlternate S D)
    {x : Fiber} (hSign : ∀ σ : Equiv.Perm Labels, ρ σ x = Equiv.Perm.sign σ • x) :
    x = ((n.factorial : K)⁻¹ * orderedChartFiberAlternate S D K a x) •
      orderedChartFiberVandermonde S D K h := by
  have he := orderedChartFiber_signedOrbit_eq_alternate_smul S D K h a ha x
  simp only [hSign, smul_smul, Int.units_mul_self, one_smul, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_ulift, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul K] at he
  have hFact : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have he' := congrArg (fun v : Fiber ↦ (n.factorial : K)⁻¹ • v) he
  simpa only [smul_smul, inv_mul_cancel₀ hFact, one_smul] using he'

/-- On the sign eigenspace the alternating functional detects every nonzero vector. -/
theorem orderedChartFiberAlternate_ne_zero_of_isSign [CharZero K]
    (a : Reduced →ₗ[Chart] Chart)
    (ha : a.comp (qMap).toLinearMap = orderedChartAlternate S D)
    {x : Fiber} (hx : x ≠ 0) (hSign : ∀ σ : Equiv.Perm Labels, ρ σ x = Equiv.Perm.sign σ • x) :
    orderedChartFiberAlternate S D K a x ≠ 0 := by
  intro haZero
  apply hx
  simpa only [haZero, mul_zero, zero_smul] using
    orderedChartFiber_eq_smul_vandermonde_of_isSign S D K h a ha hSign

end QtSelection.Geometry.Character
