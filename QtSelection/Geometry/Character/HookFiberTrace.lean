import QtSelection.Geometry.Character.HookGeneratorTrace
import QtSelection.Geometry.Character.MonomialFrobenius
import QtSelection.Geometry.Column.LengthThreeHookPerfect

/-!
# The label and torus trace on the actual length-three hook fibre
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Column MonomialChart.Atlas MonomialChart.Representable

universe u

variable (K : Type u) [Field K] [CharZero K] [Algebra ℚ K]

local notation "μ" => lengthThreeHookDiagram
private abbrev hookIndexAt (_ : Type u) : FerrersIndex.{u} lengthThreeHookDiagram.card :=
  diagramFerrersIndex lengthThreeHookDiagram
local notation "D" => hookIndexAt K
local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing K D
local notation "Fiber" => monomialIsospectralFiberRing K μ
private theorem positiveHook : 0 < lengthThreeHookDiagram.card := by decide

private abbrev hookFiberLabel (_ : Type u) : Fin 3 ≃ OrderedLabel.{u} (μ).card :=
  lengthThreeHookOrdering.symm

private abbrev hookFiberCoordinate (i : Fin 3) (b : Bool) : Fiber :=
  monomialIsospectralFiberCoordinate K μ (hookFiberLabel K i, b)

private def hookChartCoordinate (i : Fin 3) (b : Bool) : Reduced :=
  lengthThreeHookCoordinates K i b

private def hookFiberInclude : Reduced →+* Fiber :=
  (@Algebra.TensorProduct.includeRight Chart K Reduced _ _ (monomialChartPointAlgebra K μ) _
    (reducedOrderedChartAlgebra K D)).toRingHom

omit [CharZero K] [Algebra ℚ K] in
private theorem hookFiberInclude_coordinate (i : Fin 3) (b : Bool) :
    hookFiberInclude K (hookChartCoordinate K i b) = hookFiberCoordinate K i b := by
  unfold hookChartCoordinate lengthThreeHookCoordinates
  rw [reducedOrderedChartPolynomialMap_X]
  rfl

private theorem hookFiber_basis :
    ∃ b : Module.Basis (Fin 6) K Fiber, ⇑b = lengthThreeHookGenerators (hookFiberCoordinate K) := by
  let _ : Algebra Chart K := monomialChartPointAlgebra K μ
  obtain ⟨basis, hBasis⟩ := lengthThreeHookReducedChart_hasGeneratorBasis K
  let B : Module.Basis (Fin 6) Chart Reduced := basis
  have hB : ⇑B = lengthThreeHookGenerators (hookChartCoordinate K) := hBasis
  refine ⟨B.baseChange K, funext fun i ↦ ?_⟩
  change (B.baseChange K) i = _
  rw [Module.Basis.baseChange_apply]
  change hookFiberInclude K (B i) = _
  rw [congrFun hB i]
  fin_cases i
  · exact map_one (hookFiberInclude K)
  · exact hookFiberInclude_coordinate K 0 false
  · exact hookFiberInclude_coordinate K 0 true
  · exact hookFiberInclude_coordinate K 1 false
  · exact hookFiberInclude_coordinate K 1 true
  · change hookFiberInclude K (hookChartCoordinate K 0 false * hookChartCoordinate K 1 true -
        hookChartCoordinate K 1 false * hookChartCoordinate K 0 true) =
      hookFiberCoordinate K 0 false * hookFiberCoordinate K 1 true -
        hookFiberCoordinate K 1 false * hookFiberCoordinate K 0 true
    simp only [map_sub, map_mul, hookFiberInclude_coordinate]

omit [CharZero K] in
private theorem hookFiber_trace_scalar (b : Bool) :
    ∃ s : K, hookFiberCoordinate K 0 b + hookFiberCoordinate K 1 b + hookFiberCoordinate K 2 b =
      algebraMap K Fiber s := by
  let _ : Algebra Chart K := monomialChartPointAlgebra K μ
  obtain ⟨scalar, hScalar⟩ := lengthThreeHookCoordinates_trace K b
  let s : Chart := scalar
  have hs : hookChartCoordinate K 0 b + hookChartCoordinate K 1 b +
      hookChartCoordinate K 2 b = algebraMap Chart Reduced s := hScalar
  refine ⟨monomialChartPoint K μ s, ?_⟩
  have h := congrArg (hookFiberInclude K) hs
  simp only [map_add, hookFiberInclude_coordinate] at h
  refine h.trans ?_
  change (1 : K) ⊗ₜ[Chart] (algebraMap Chart Reduced s) =
    (monomialChartPoint K μ s) ⊗ₜ[Chart] (1 : Reduced)
  exact (Algebra.TensorProduct.algebraMap_apply' (A := K) (B := Reduced) s).symm

private theorem hookFiber_trace_zero (b : Bool) :
    hookFiberCoordinate K 0 b + hookFiberCoordinate K 1 b + hookFiberCoordinate K 2 b = 0 := by
  obtain ⟨s, hs⟩ := hookFiber_trace_scalar K b
  let t : Kˣ := Units.mk0 2 (by norm_num)
  let scale := monomialIsospectralFiberScale K μ t t
  have hw (i : Fin 3) : scale (hookFiberCoordinate K i b) = (2 : K) • hookFiberCoordinate K i b := by
    change monomialIsospectralFiberScale K μ t t
      (monomialIsospectralFiberCoordinate K μ (hookFiberLabel K i, b)) = _
    rw [monomialIsospectralFiberScale_coordinate]
    cases b <;> rfl
  have h := congrArg scale hs
  simp only [map_add, hw, AlgHom.commutes] at h
  rw [← hs, ← smul_add, ← smul_add, two_smul] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

private theorem permPartitionFixed_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) : σ.partition.parts.count 1 = Fintype.card (Function.fixedPoints σ) := by
  have hOne : 1 ∉ σ.cycleType := fun h ↦ (by decide : ¬ 2 ≤ 1) (Equiv.Perm.two_le_of_mem_cycleType h)
  rw [Equiv.Perm.parts_partition, Multiset.count_add, Multiset.count_eq_zero.mpr hOne,
    Multiset.count_replicate_self, zero_add, σ.card_fixedPoints, σ.sum_cycleType]

/-- The torus and permutation trace on the actual monomial hook fibre. -/
theorem eval_monomialIsospectralFiberTracePolynomial_hook [Infinite K]
    (σ : Equiv.Perm (OrderedLabel.{u} (μ).card)) (uWeight vWeight : Kˣ) :
    MvPolynomial.eval (CycleForm.pencilWeights (uWeight : K) (vWeight : K))
      (monomialIsospectralFiberTracePolynomial K μ positiveHook σ) =
    1 + ((uWeight : K) + vWeight) * ((σ.partition.parts.count 1 : K) - 1) +
      (uWeight : K) * vWeight * ((Equiv.Perm.sign σ : ℤ) : K) := by
  let _ : Algebra Chart K := monomialChartPointAlgebra K μ
  obtain ⟨B, hB⟩ := hookFiber_basis K
  let π := (hookFiberLabel K).symm.permCongr σ
  let act : Fiber →ₐ[K] Fiber := orderedChartFiberRelabel K D K σ
  let weights : Fiber →ₐ[K] Fiber := monomialIsospectralFiberScale K μ uWeight vWeight
  have hAct (i : Fin 3) (b : Bool) : act (hookFiberCoordinate K i b) = hookFiberCoordinate K (π i) b := by
    change orderedChartFiberRelabel K D K σ (orderedChartFiberCoordinate K D K (hookFiberLabel K i, b)) =
      orderedChartFiberCoordinate K D K (hookFiberLabel K (π i), b)
    have hm : hookFiberLabel K (π i) = σ (hookFiberLabel K i) := by
      change hookFiberLabel K ((hookFiberLabel K).symm (σ (hookFiberLabel K i))) = _
      exact (hookFiberLabel K).apply_symm_apply _
    exact (orderedChartFiberRelabel_coordinate K D K σ (hookFiberLabel K i, b)).trans
      (congrArg (fun j ↦ orderedChartFiberCoordinate K D K (j, b)) hm.symm)
  have hWeight (i : Fin 3) (b : Bool) :
      weights (hookFiberCoordinate K i b) = (if b then (vWeight : K) else (uWeight : K)) •
        hookFiberCoordinate K i b :=
    monomialIsospectralFiberScale_coordinate K μ uWeight vWeight (hookFiberLabel K i, b)
  rw [eval_monomialIsospectralFiberTracePolynomial]
  change LinearMap.trace K Fiber (weights.toLinearMap * act.toLinearMap) = _
  rw [lengthThreeHookGenerator_trace (hookFiberCoordinate K) B hB (hookFiber_trace_zero K) π act weights
      (uWeight : K) (vWeight : K) hAct hWeight, ← permPartitionFixed_card π]
  have hParts : π.partition.parts = σ.partition.parts := partition_parts_permCongr (hookFiberLabel K).symm σ
  have hSign : Equiv.Perm.sign π = Equiv.Perm.sign σ := Equiv.Perm.sign_permCongr (hookFiberLabel K).symm σ
  rw [hParts, hSign]

end QtSelection.Geometry.Character
