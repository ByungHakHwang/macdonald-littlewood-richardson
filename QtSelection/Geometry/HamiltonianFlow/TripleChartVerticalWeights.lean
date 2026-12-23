import QtSelection.Geometry.HamiltonianFlow.TripleChartTraceScaling
import QtSelection.Geometry.HamiltonianFlow.VerticalEquations

/-!
# The triple Ferrers coordinate algebra is spanned by integral weight vectors
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart.Atlas MonomialChart.Representable MvPolynomial TraceBridge
open Character (hilbertTripleChartLeft hilbertTripleChartRight hilbertTripleChartOutput tripleChartScale)
open Algebra.TensorProduct
open scoped TensorProduct

set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 4

private theorem image_ferrersChart_mem_verticalWeightSpan
    {A ι : Type} [CommRing A] [Algebra ℂ A] [Fintype ι] [DecidableEq ι]
    (τ : ℂˣ → A ≃ₐ[ℂ] A) (W : ι → ℕ × ℕ) (f : CoordinateRing ℂ W →ₐ[ℂ] A)
    (hf : ∀ t : ℂˣ, ∀ z, τ t (f z) = f (chartScale ℂ W 1 t z))
    (z : CoordinateRing ℂ W) : f z ∈ verticalWeightSpan τ := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  let q := f.comp (Ideal.Quotient.mkₐ ℂ (equationIdeal ℂ W))
  change q p ∈ verticalWeightSpan τ
  induction p using MvPolynomial.induction_on with
  | C c =>
    change q (algebraMap ℂ (Polynomials ℂ ι) c) ∈ _
    rw [q.commutes]
    exact algebraMap_mem_verticalWeightSpan τ c
  | add p r hp hr =>
    rw [map_add]
    exact (verticalWeightSpan τ).add_mem hp hr
  | mul_X p j hp =>
    rw [map_mul]
    apply mul_mem_verticalWeightSpan τ hp
    rcases j with ⟨i, j⟩ | ⟨i, j⟩ | i
    · refine mem_verticalWeightSpan_of_weight τ (d := Int.ofNat (W j).2 - Int.ofNat (W i).2) ?_
      intro t
      change τ t (f (coordinateX W i j)) = _
      rw [hf, chartScale_y_coordinateX, map_smul]
      rfl
    · refine mem_verticalWeightSpan_of_weight τ (d := 1 + Int.ofNat (W j).2 - Int.ofNat (W i).2) ?_
      intro t
      change τ t (f (coordinateY W i j)) = _
      rw [hf, chartScale_y_coordinateY, map_smul]
      rfl
    · refine mem_verticalWeightSpan_of_weight τ (d := - Int.ofNat (W i).2) ?_
      intro t
      change τ t (f (coordinateVector (K := ℂ) W i)) = _
      rw [hf, chartScale_y_coordinateVector, map_smul]
      rfl

variable {n m : ℕ} (D : FerrersIndex.{0} n) (E : FerrersIndex.{0} m) (F : FerrersIndex.{0} (n + m))

local notation "𝒜" => TripleChartRing ℂ D E F
local notation "A₁" => CoordinateRing ℂ (ferrersWords D)
local notation "A₂" => CoordinateRing ℂ (ferrersWords E)
local notation "A₃" => CoordinateRing ℂ (ferrersWords F)
local notation "P" => PairRing ℂ D E
local notation "L" => (hilbertTripleChartLeft (K := ℂ) (A := A₁) (B := A₂) (C := A₃))
local notation "R" => (hilbertTripleChartRight (K := ℂ) (A := A₁) (B := A₂) (C := A₃))
local notation "O" => (hilbertTripleChartOutput (K := ℂ) (A := A₁) (B := A₂) (C := A₃))
local notation "τ" => tripleChartScale ℂ D E F 1

/-- Every function on the actual triple Ferrers chart is a finite sum of
vertical weight vectors. -/
theorem tripleChart_verticalWeightSpan_eq_top : verticalWeightSpan τ = ⊤ := by
  have hL (a : A₁) : L a ∈ verticalWeightSpan τ :=
    image_ferrersChart_mem_verticalWeightSpan τ (ferrersWords D) L (fun t ↦ tripleScale_left D E F 1 t) a
  have hR (a : A₂) : R a ∈ verticalWeightSpan τ :=
    image_ferrersChart_mem_verticalWeightSpan τ (ferrersWords E) R (fun t ↦ tripleScale_right D E F 1 t) a
  have hO (a : A₃) : O a ∈ verticalWeightSpan τ :=
    image_ferrersChart_mem_verticalWeightSpan τ (ferrersWords F) O (fun t ↦ tripleScale_output D E F 1 t) a
  let incl : P →ₐ[ℂ] 𝒜 := includeLeft
  have hP (a : P) : incl a ∈ verticalWeightSpan τ := by
    induction a using TensorProduct.inductionOn with
    | tmul a b =>
      have h : a ⊗ₜ[ℂ] b = (includeLeft : A₁ →ₐ[ℂ] P) a * (includeRight : A₂ →ₐ[ℂ] P) b := by
        change a ⊗ₜ[ℂ] b = (a ⊗ₜ[ℂ] (1 : A₂)) * ((1 : A₁) ⊗ₜ[ℂ] b)
        rw [tmul_mul_tmul, mul_one, one_mul]
      rw [h, map_mul]
      exact mul_mem_verticalWeightSpan τ (hL a) (hR b)
    | add a b ha hb =>
      rw [map_add]
      exact (verticalWeightSpan τ).add_mem ha hb
  apply top_unique
  intro z hz
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    have h : a ⊗ₜ[ℂ] b = incl a * O b := by
      change a ⊗ₜ[ℂ] b = (a ⊗ₜ[ℂ] (1 : A₃)) * ((1 : P) ⊗ₜ[ℂ] b)
      rw [tmul_mul_tmul, mul_one, one_mul]
    rw [h]
    exact mul_mem_verticalWeightSpan τ (hP a) (hO b)
  | add a b ha hb => exact (verticalWeightSpan τ).add_mem ha hb

end QtSelection.Geometry.HamiltonianFlow
