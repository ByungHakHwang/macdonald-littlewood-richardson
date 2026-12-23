import QtSelection.Geometry.Character.HaimanUniqueness
import QtSelection.Geometry.Character.HaimanAxisKoszulComplex

/-!
# One-axis Koszul traces for the geometric Frobenius character

An equivariant differential on the tensor product terms gives a homological
description of the one-axis plethystic factor. The support test only needs
the corresponding Schur bound on each homology character.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas QtSelection.Macdonald PartitionDivision.Macdonald

private instance : Infinite QTField :=
  Infinite.of_injective (fun r : ℚ ↦ algebraMap QTPolynomial QTField (MvPolynomial.C r))
    ((IsFractionRing.injective QTPolynomial QTField).comp (MvPolynomial.C_injective (Fin 2) ℚ))

section Traces

variable (K : Type) [Field K] (μ : YoungDiagram)

private abbrev orderedLabels (n : ℕ) : Type := OrderedLabel.{0} n

local notation "L" => orderedLabels μ.card
local notation "F" => monomialIsospectralFiberRing K μ

private def orderedCycleRepresentative (p : μ.card.Partition) : Equiv.Perm L :=
  Classical.choose (partition_surjective (α := L) ((monomialLabelPartitionEquiv K μ).symm p))

omit [Field K] in
private theorem orderedCycleRepresentative_partition (p : μ.card.Partition) :
    monomialLabelPartitionEquiv K μ (orderedCycleRepresentative K μ p).partition = p :=
  (monomialLabelPartitionEquiv K μ).eq_symm_apply.mp
    (Classical.choose_spec (partition_surjective (α := L) ((monomialLabelPartitionEquiv K μ).symm p)))

variable {V : ℕ → Type} [∀ r, AddCommGroup (V r)] [∀ r, Module K (V r)]
  (C : LinearChain K V)

private def chainHomologyTrace {k : Type} [Field k] {V : ℕ → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    {C : LinearChain k V} (A : C.Action) (r : ℕ) : k :=
  LinearMap.trace k (C.homology r) (A.onHomology r)

/-- The power-sum coordinates obtained by taking the cycle-type traces of the
specified chain actions on one homology group. -/
def monomialAxisKoszulHomologyCoordinates
    (A : Equiv.Perm (OrderedLabel.{0} μ.card) → C.Action) (r : ℕ) (p : μ.card.Partition) : K :=
  (partitionZ p : K)⁻¹ * chainHomologyTrace (A (orderedCycleRepresentative K μ p)) r

/-- Euler–Poincaré on these terms gives the plethystic factor of the actual
geometric Frobenius coordinates. -/
theorem monomialAxisKoszulHomology_alternatingCoordinates
    (A : Equiv.Perm (OrderedLabel.{0} μ.card) → C.Action) [Infinite K]
    [∀ r, FiniteDimensional K (V r)] (hμ : 0 < μ.card)
    (a b : Kˣ) (axis : Bool)
    (hAction : ∀ σ r, LinearMap.trace K (V r) ((A σ).term r) =
      LinearMap.trace K (monomialAxisKoszulTerm K μ r) (monomialAxisKoszulTermMap K μ hμ a b axis σ r))
    (hTop : C.differential μ.card = 0) (p : μ.card.Partition) :
    (p.parts.map (fun r ↦ 1 - CycleForm.pencilWeights (a : K) (b : K) axis ^ r)).prod *
        monomialIsospectralFiberFrobeniusCoordinates K μ hμ (a : K) (b : K) p =
      ∑ r ∈ Finset.range (μ.card + 1), (-1 : K) ^ r * monomialAxisKoszulHomologyCoordinates K μ C A r p := by
  let σ := orderedCycleRepresentative K μ p
  have hp : monomialLabelPartitionEquiv K μ σ.partition = p :=
    orderedCycleRepresentative_partition K μ p
  have hZ : partitionZ σ.partition = partitionZ p := by
    rw [← hp, monomialLabelPartitionEquiv, partitionDegreeCongr_partitionZ]
  have hParts : σ.partition.parts = p.parts := by
    rw [← hp, monomialLabelPartitionEquiv, partitionDegreeCongr_parts]
  have hTrace := (A σ).alternating_trace_eq_homology μ.card hTop
  simp_rw [hAction σ] at hTrace
  rw [monomialAxisKoszulTermTrace K μ hμ a b axis σ, hParts] at hTrace
  have hFib := monomialIsospectralFiberFrobeniusCoordinates_partition K μ hμ σ a b
  rw [hp, hZ] at hFib
  rw [hFib, mul_left_comm, mul_comm _ (LinearMap.trace K F _), hTrace]
  simp only [monomialAxisKoszulHomologyCoordinates, Finset.mul_sum, mul_left_comm, σ, chainHomologyTrace]

end Traces

variable (μ : YoungDiagram) {V : ℕ → Type} [∀ r, AddCommGroup (V r)] [∀ r, Module QTField (V r)]
  [∀ r, FiniteDimensional QTField (V r)] (C : LinearChain QTField V)

/-- Suppose that the chain actions have the same traces as the axis Koszul terms. If the expansion
of every homology character lies in the upper Schur span of `p`, then so does the plethystic
multiple of the geometric Frobenius coordinates. The number of variables is at least the size
of `μ`. -/
theorem monomialAxisKoszul_schurSupport
    (A : Equiv.Perm (OrderedLabel.{0} μ.card) → C.Action) (hμ : 0 < μ.card)
    (a b : QTFieldˣ) (axis : Bool) {N : ℕ} (hN : μ.card ≤ N) (p : μ.card.Partition)
    (hAction : ∀ σ r, LinearMap.trace QTField (V r) ((A σ).term r) =
      LinearMap.trace QTField (monomialAxisKoszulTerm QTField μ r)
        (monomialAxisKoszulTermMap QTField μ hμ a b axis σ r))
    (hTop : C.differential μ.card = 0)
    (hSupport : ∀ r ∈ Finset.range (μ.card + 1),
      powerSumVectorExpansion N (monomialAxisKoszulHomologyCoordinates QTField μ C A r) ∈ upperSchurSpan hN p) :
    plethysticMultiplyVector N (CycleForm.pencilWeights (a : QTField) (b : QTField) axis)
      (monomialIsospectralFiberFrobeniusCoordinates QTField μ hμ (a : QTField) (b : QTField)) ∈
      upperSchurSpan hN p := by
  have hEq : plethysticMultiplyVector N (CycleForm.pencilWeights (a : QTField) (b : QTField) axis)
      (monomialIsospectralFiberFrobeniusCoordinates QTField μ hμ (a : QTField) (b : QTField)) =
        ∑ r ∈ Finset.range (μ.card + 1),
          (-1 : QTField) ^ r • powerSumVectorExpansion N (monomialAxisKoszulHomologyCoordinates QTField μ C A r) := by
    unfold plethysticMultiplyVector plethysticMultiplyWeight powerSumVectorExpansion
    simp_rw [monomialAxisKoszulHomology_alternatingCoordinates QTField μ C A hμ a b axis hAction hTop,
      Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  rw [hEq]
  exact Submodule.sum_mem _ (fun r hr ↦ Submodule.smul_mem _ _ (hSupport r hr))

end QtSelection.Geometry.Character
