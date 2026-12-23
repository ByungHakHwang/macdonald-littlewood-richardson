import QtSelection.Geometry.Character.MacdonaldFormula
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.MonomialFiberCharacter

/-!
# The geometric Frobenius coordinates at monomial points
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MvPolynomial YoungDiagram

universe u

variable (K : Type u) [Field K] [Infinite K] (μ : YoungDiagram) (h : 0 < μ.card)

private abbrev monomialOrderedLabels (_ : Type u) (n : ℕ) := OrderedLabel.{u} n

local notation "L" => monomialOrderedLabels K μ.card
local notation "ρDegree" => monomialIsospectralFiberLabelRepresentationOnDegree K μ h

/-- The graded fibre character evaluated on a conjugacy class of the label group. -/
def monomialIsospectralFiberPartitionTracePolynomial (p : (Fintype.card L).Partition) : MvPolynomial Bool K :=
  ∑ m ∈ (monomialIsospectralFiberHomogeneousSubmodule_finite_support K μ h).toFinset,
    C (partitionTrace (α := L) (V := ↥(monomialIsospectralFiberHomogeneousSubmodule K μ m)) (ρDegree m) p) *
      (X false ^ m.1 * X true ^ m.2)

@[simp]
theorem monomialIsospectralFiberPartitionTracePolynomial_partition (σ : Equiv.Perm L) :
    monomialIsospectralFiberPartitionTracePolynomial K μ h σ.partition =
      monomialIsospectralFiberTracePolynomial K μ h σ := by
  simp only [monomialIsospectralFiberPartitionTracePolynomial, monomialIsospectralFiberTracePolynomial,
    partitionTrace_partition, Representation.character]

/-- The cycle-type partitions of the label set have the diagram's degree. -/
def monomialLabelPartitionEquiv : (Fintype.card L).Partition ≃ μ.card.Partition :=
  partitionDegreeCongr (by simp)

/-- The bidegree-weighted power-sum Frobenius coordinates of the actual
monomial isospectral fibre. -/
def monomialIsospectralFiberFrobeniusCoordinates (q t : K) : μ.card.Partition → K :=
  frobeniusCoefficients fun p ↦ eval (CycleForm.pencilWeights q t)
    (monomialIsospectralFiberPartitionTracePolynomial K μ h ((monomialLabelPartitionEquiv K μ).symm p))

/-- On a cycle type the geometric Frobenius coordinate is the actual torus
and label trace divided by the centralizer order. -/
theorem monomialIsospectralFiberFrobeniusCoordinates_partition (σ : Equiv.Perm L) (a b : Kˣ) :
    monomialIsospectralFiberFrobeniusCoordinates K μ h (a : K) (b : K)
        (monomialLabelPartitionEquiv K μ σ.partition) =
      (partitionZ σ.partition : K)⁻¹ * LinearMap.trace K (monomialIsospectralFiberRing K μ)
        (monomialIsospectralFiberTorusRepresentation K μ (a, b) * monomialIsospectralFiberLabelRepresentation K μ h σ) := by
  rw [monomialIsospectralFiberFrobeniusCoordinates, frobeniusCoefficients, Equiv.symm_apply_apply,
      monomialIsospectralFiberPartitionTracePolynomial_partition,
      eval_monomialIsospectralFiberTracePolynomial, monomialLabelPartitionEquiv,
      partitionDegreeCongr_partitionZ]

end QtSelection.Geometry.Character
