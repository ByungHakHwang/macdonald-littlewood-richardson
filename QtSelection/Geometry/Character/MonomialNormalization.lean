import QtSelection.Geometry.Character.MonomialFrobenius
import QtSelection.Geometry.Character.ModifiedNormalization
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.FullInvariants

/-!
# The trivial character in the monomial isospectral fibre
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable MvPolynomial

universe u

variable (K : Type u) [Field K] [Algebra ℚ K] (μ : YoungDiagram) (h : 0 < μ.card)

private abbrev orderedLabelsAt (_ : Type u) (n : ℕ) := OrderedLabel.{u} n

local notation "Labels" => orderedLabelsAt K μ.card
local notation "G" => Equiv.Perm Labels
local notation "D" => diagramFerrersIndex μ
local notation "Fiber" => monomialIsospectralFiberRing K μ
local notation "ρ" => monomialIsospectralFiberLabelRepresentation K μ h
local notation "torus" => monomialIsospectralFiberTorusRepresentation K μ
local notation "weight" => (Fintype.card G : K)⁻¹

local instance : Algebra (CoordinateRing K (ferrersWords (diagramFerrersIndex μ))) K :=
  monomialChartPointAlgebra K μ

local instance : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective

local instance : Infinite K := Infinite.of_injective (fun n : ℕ ↦ (n : K)) (Nat.cast_injective (R := K))

/-- The vectors invariant under all labels are exactly the scalars in the actual fibre. -/
def monomialIsospectralFiberLabelInvariantsEquiv : K ≃ₗ[K] Representation.invariants ρ :=
  (orderedChartFiberFullInvariantEquivOfReducedBase K D K h).toLinearEquiv.trans
    (LinearEquiv.ofEq (orderedChartFiberFullInvariantSubalgebra K D K).toSubmodule
      (Representation.invariants ρ) (by
        apply Submodule.ext
        intro x
        change x ∈ orderedChartFiberFullInvariantSubalgebra K D K ↔
          ∀ σ : G, orderedChartFiberRelabel K D K σ x = x
        exact (mem_fixedSubalgebra _)))

@[simp]
theorem coe_monomialIsospectralFiberLabelInvariantsEquiv_apply (c : K) :
    (monomialIsospectralFiberLabelInvariantsEquiv K μ h c : Fiber) = algebraMap K Fiber c := by
  simp only [monomialIsospectralFiberLabelInvariantsEquiv, LinearEquiv.trans_apply]
  exact coe_orderedChartFiberFullInvariantEquivOfReducedBase_apply K D K h c

/-- The trivial label representation occurs with multiplicity one. -/
theorem finrank_monomialIsospectralFiberLabelInvariants : Module.finrank K (Representation.invariants ρ) = 1 := by
  rw [← (monomialIsospectralFiberLabelInvariantsEquiv K μ h).finrank_eq, Module.finrank_self]

/-- The trivial label representation carries trivial torus weight. -/
theorem monomialIsospectralFiberTorus_apply_of_labelInvariant (a b : Kˣ) {x : Fiber}
    (hx : x ∈ Representation.invariants ρ) : torus (a, b) x = x := by
  obtain ⟨c, hc⟩ := (monomialIsospectralFiberLabelInvariantsEquiv K μ h).surjective ⟨x, hx⟩
  have hv : algebraMap K Fiber c = x :=
    (coe_monomialIsospectralFiberLabelInvariantsEquiv_apply K μ h c).symm.trans (congrArg Subtype.val hc)
  rw [← hv]
  exact (monomialIsospectralFiberScale K μ a b).commutes c

private theorem normalized_joint_trace (a b : Kˣ) :
    weight * (∑ σ : G, LinearMap.trace K Fiber (torus (a, b) * ρ σ)) = 1 := by
  let _ := monomialIsospectralFiberRing_finite K μ h
  let _ : Invertible (Fintype.card G : K) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let _ := Module.Free.of_divisionRing K ↥(Representation.invariants ρ)
  let _ := Module.Free.of_divisionRing K ↥(LinearMap.ker (Representation.averageMap ρ))
  have hAverage : Representation.averageMap ρ = weight • ∑ σ : G, ρ σ := by
    simp only [Representation.averageMap, GroupAlgebra.average, map_smul, map_sum, invOf_eq_inv,
      Representation.asAlgebraHom_of]
  have hTorus : torus (a, b) * Representation.averageMap ρ = Representation.averageMap ρ := by
    apply LinearMap.ext
    intro x
    exact monomialIsospectralFiberTorus_apply_of_labelInvariant K μ h a b
      (Representation.averageMap_invariant ρ x)
  have hTrace : LinearMap.trace K Fiber (torus (a, b) * Representation.averageMap ρ) =
      weight * (∑ σ : G, LinearMap.trace K Fiber (torus (a, b) * ρ σ)) := by
    rw [hAverage, Algebra.mul_smul_comm, Finset.mul_sum, map_smul, map_sum, smul_eq_mul]
  rw [← hTrace, hTorus, (Representation.isProj_averageMap ρ).trace,
    finrank_monomialIsospectralFiberLabelInvariants, Nat.cast_one]

/-- Averaging the bidegree-weighted trace against the trivial permutation
character gives the constant polynomial one. -/
theorem monomialIsospectralFiberTracePolynomial_average :
    weight • (∑ σ : G, monomialIsospectralFiberTracePolynomial K μ h σ) = 1 := by
  let Q : Set K := ({0} : Set K)ᶜ
  apply MvPolynomial.funext_set (fun _ : Bool ↦ Q) (fun _ ↦ (Set.finite_singleton (0 : K)).infinite_compl)
  intro z hz
  have hNZ (b : Bool) : z b ≠ 0 := hz b (Set.mem_univ b)
  let a := Units.mk0 (z false) (hNZ false)
  let b := Units.mk0 (z true) (hNZ true)
  have hWeights : z = CycleForm.pencilWeights (a : K) (b : K) := by
    funext i
    cases i <;> rfl
  rw [hWeights]
  simp only [smul_eq_C_mul, map_mul, eval_C, map_sum, map_one, eval_monomialIsospectralFiberTracePolynomial]
  exact normalized_joint_trace K μ h a b

/-- Specialization to a single symmetric-function letter gives one for the
actual geometric Frobenius coordinates. -/
theorem sum_monomialIsospectralFiberFrobeniusCoordinates_eq_one (q t : K) :
    ∑ p : μ.card.Partition, monomialIsospectralFiberFrobeniusCoordinates K μ h q t p = 1 := by
  let ψ := monomialIsospectralFiberPartitionTracePolynomial K μ h
  have hPart := average_by_partition (K := K) (α := Labels) ψ
  simp only [ψ, monomialIsospectralFiberPartitionTracePolynomial_partition] at hPart
  have hSum : (∑ p : (Fintype.card Labels).Partition, ((partitionZ p : K)⁻¹) • ψ p) = 1 := by
    rw [← hPart, ← Fintype.card_perm]
    exact monomialIsospectralFiberTracePolynomial_average K μ h
  have hEval := congrArg (eval (CycleForm.pencilWeights q t)) hSum
  simp only [map_sum, smul_eq_C_mul, map_mul, eval_C, map_one] at hEval
  rw [← hEval]
  symm
  refine Fintype.sum_equiv (monomialLabelPartitionEquiv K μ) _ _ (fun p ↦ ?_)
  rw [monomialIsospectralFiberFrobeniusCoordinates, frobeniusCoefficients, Equiv.symm_apply_apply,
    monomialLabelPartitionEquiv, partitionDegreeCongr_partitionZ]

end QtSelection.Geometry.Character
