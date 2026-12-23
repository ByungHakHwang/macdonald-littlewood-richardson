import QtSelection.Geometry.Character.HookFiberTrace
import QtSelection.Geometry.Character.HookMacdonald

/-!
# The geometric trace comparison for the length-three hook
-/

noncomputable section

namespace QtSelection.Geometry.Character

open Column MonomialChart.Atlas MvPolynomial YoungDiagram

local instance : Infinite QTField :=
  Infinite.of_injective (algebraMap ℚ QTField) (algebraMap ℚ QTField).injective

private abbrev hookPositive : 0 < lengthThreeHookDiagram.card := by decide
private abbrev HookLabel := OrderedLabel.{0} lengthThreeHookDiagram.card

private theorem modifiedMacdonaldCoords_transport {d e N : ℕ} (c : d = e)
    (h : d ≤ N) (h' : e ≤ N) (lam ρ : d.Partition) :
    modifiedMacdonaldCoords h lam ρ =
      modifiedMacdonaldCoords h' (partitionDegreeCongr c lam) (partitionDegreeCongr c ρ) := by
  cases c
  rfl

private theorem partitionDegreeCongr_toPartition (μ : YoungDiagram) {d : ℕ} (c : μ.card = d) :
    partitionDegreeCongr c (μ.toPartition rfl) = μ.toPartition c := by
  cases c
  rfl

/-- The trace formula on the actual ordered monomial fibre of the hook gives
its modified Macdonald Frobenius coordinates. -/
theorem monomialIsospectralFiberFrobeniusCoordinates_lengthThreeHook_of_trace {N : ℕ}
    (h : lengthThreeHookDiagram.card ≤ N)
    (hTrace : ∀ (σ : Equiv.Perm HookLabel) (u v : QTFieldˣ),
      eval (CycleForm.pencilWeights (u : QTField) (v : QTField))
        (monomialIsospectralFiberTracePolynomial QTField lengthThreeHookDiagram hookPositive σ) =
        1 + ((u : QTField) + (v : QTField)) * ((σ.partition.parts.count 1 : QTField) - 1) +
          (u : QTField) * (v : QTField) * ((Equiv.Perm.sign σ : ℤ) : QTField)) :
    monomialIsospectralFiberFrobeniusCoordinates QTField lengthThreeHookDiagram
        hookPositive qParameter tParameter⁻¹ =
      modifiedMacdonaldCoords h (lengthThreeHookDiagram.toPartition rfl) := by
  classical
  funext p
  let c : lengthThreeHookDiagram.card = 3 := rfl
  let r := partitionDegreeCongr c p
  have hN : 3 ≤ N := c ▸ h
  have hpart : partitionDegreeCongr c (lengthThreeHookDiagram.toPartition rfl) =
      lengthThreeHookPartition := (partitionDegreeCongr_toPartition _ c).trans
    (lengthThreeHookDiagram_toPartition c)
  have hm : modifiedMacdonaldCoords h (lengthThreeHookDiagram.toPartition rfl) p =
      frobeniusCoefficients (lengthThreeHookTrace qParameter tParameter⁻¹) r := by
    rw [modifiedMacdonaldCoords_transport c h hN, hpart,
      modifiedMacdonaldCoords_lengthThreeHook_eq_frobenius]
  rw [hm]
  let E := monomialLabelPartitionEquiv QTField lengthThreeHookDiagram
  obtain ⟨σ, hσ⟩ := partition_surjective (α := HookLabel) (E.symm p)
  have hp : E σ.partition = p := E.eq_symm_apply.mp hσ
  have hparts : r.parts = σ.partition.parts := by
    change (partitionDegreeCongr c p).parts = _
    rw [partitionDegreeCongr_parts, ← hp]
    exact partitionDegreeCongr_parts _ _
  have hs : ((Equiv.Perm.sign σ : ℤ) : QTField) =
      (σ.partition.parts.map fun k ↦ (-1 : QTField) ^ (k - 1)).prod :=
    permutationSign_eq_prod_parts (k := QTField) (MonoidHom.id (Equiv.Perm HookLabel)) σ
  have hZ : partitionZ r = partitionZ p := partitionDegreeCongr_partitionZ _ _
  change σ.partition = (monomialLabelPartitionEquiv QTField lengthThreeHookDiagram).symm p at hσ
  have ht := hTrace σ (Units.mk0 qParameter qParameter_ne_zero)
    (Units.mk0 tParameter⁻¹ (inv_ne_zero tParameter_ne_zero))
  simp only [Units.val_mk0] at ht
  rw [monomialIsospectralFiberFrobeniusCoordinates, frobeniusCoefficients, frobeniusCoefficients,
    ← hσ, monomialIsospectralFiberPartitionTracePolynomial_partition, ht,
    hZ, lengthThreeHookTrace, columnCycleSign, hparts, hs]

/-- The actual monomial fibre of the `(2,1)` hook satisfies Haiman's Frobenius identity. -/
theorem monomialIsospectralFiberFrobeniusCoordinates_hook {N : ℕ}
    (h : lengthThreeHookDiagram.card ≤ N) :
    monomialIsospectralFiberFrobeniusCoordinates QTField lengthThreeHookDiagram
        hookPositive qParameter tParameter⁻¹ =
      modifiedMacdonaldCoords h (lengthThreeHookDiagram.toPartition rfl) :=
  monomialIsospectralFiberFrobeniusCoordinates_lengthThreeHook_of_trace h
    (eval_monomialIsospectralFiberTracePolynomial_hook QTField)

end QtSelection.Geometry.Character
