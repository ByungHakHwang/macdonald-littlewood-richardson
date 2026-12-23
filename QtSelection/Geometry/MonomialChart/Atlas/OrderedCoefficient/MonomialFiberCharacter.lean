import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.MonomialFiberGrading
import Mathlib.Algebra.DirectSum.LinearMap

/-!
# The graded label character of the monomial isospectral fibre

The two independent powers of the trace polynomial record the horizontal
and vertical torus weights of the label representations.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open MvPolynomial

universe u

variable (K : Type u) [Field K] [Infinite K] (μ : YoungDiagram) (h : 0 < μ.card)

local notation "Fiber" => monomialIsospectralFiberRing K μ
local notation "gradedPiece" => monomialIsospectralFiberHomogeneousSubmodule K μ
local notation "degreeSupport" => monomialIsospectralFiberHomogeneousSubmodule_finite_support K μ h
local notation "ρ" => monomialIsospectralFiberLabelRepresentation K μ h
local notation "ρDegree" => monomialIsospectralFiberLabelRepresentationOnDegree K μ h
local notation "torus" => monomialIsospectralFiberTorusRepresentation K μ

/-- The degree characters determine a polynomial in the horizontal and vertical variables. -/
def monomialIsospectralFiberTracePolynomial (σ : Equiv.Perm (OrderedLabel.{u} μ.card)) :
    MvPolynomial Bool K :=
  ∑ m ∈ (degreeSupport).toFinset, C (LinearMap.trace K (gradedPiece m) (ρDegree m σ)) * (X false ^ m.1 * X true ^ m.2)

/-- The graded trace polynomial specializes to the trace of a torus element
composed with the label permutation on the actual isospectral fibre. -/
theorem eval_monomialIsospectralFiberTracePolynomial (σ : Equiv.Perm (OrderedLabel.{u} μ.card)) (a b : Kˣ) :
    eval (CycleForm.pencilWeights (a : K) (b : K)) (monomialIsospectralFiberTracePolynomial K μ h σ) =
      LinearMap.trace K Fiber (torus (a, b) * ρ σ) := by
  let _ := monomialIsospectralFiberRing_finite K μ h
  let _ := monomialIsospectralFiberGradedAlgebra K μ
  let _ : ∀ m, Module.Free K (gradedPiece m) := fun m ↦ Module.Free.of_divisionRing K (gradedPiece m)
  let _ : ∀ m, Module.Finite K (gradedPiece m) := fun _ ↦ inferInstance
  let χ (m : ℕ × ℕ) := (a : K) ^ m.1 * (b : K) ^ m.2
  have hStable (m : ℕ × ℕ) : Set.MapsTo (torus (a, b) * ρ σ) (gradedPiece m) (gradedPiece m) := by
    intro x hx
    change torus (a, b) (ρ σ x) ∈ gradedPiece m
    have hmem := monomialIsospectralFiberLabelRepresentation_mem_homogeneous K μ h σ m hx
    rw [monomialIsospectralFiberTorus_on_homogeneous K μ a b m hmem]
    exact (gradedPiece m).smul_mem (χ m) hmem
  have hDegree (m : ℕ × ℕ) : (torus (a, b) * ρ σ).restrict (hStable m) = χ m • ρDegree m σ := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change torus (a, b) (ρ σ (x : Fiber)) = χ m • ρ σ (x : Fiber)
    exact monomialIsospectralFiberTorus_on_homogeneous K μ a b m
      (monomialIsospectralFiberLabelRepresentation_mem_homogeneous K μ h σ m x.property)
  rw [LinearMap.trace_eq_sum_trace_restrict' (DirectSum.Decomposition.isInternal gradedPiece) degreeSupport hStable,
    monomialIsospectralFiberTracePolynomial, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [hDegree, map_smul, smul_eq_mul, map_mul, map_mul, map_pow, map_pow, eval_X, eval_X, eval_C,
    CycleForm.pencilWeights_false, CycleForm.pencilWeights_true, mul_comm]

end QtSelection.Geometry.MonomialChart.Atlas
