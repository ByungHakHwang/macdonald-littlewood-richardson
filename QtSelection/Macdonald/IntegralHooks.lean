import QtSelection.Jack.AssignedHooks
import QtSelection.Macdonald.IntegralPairing

/-!
# The selected-hook formula for integral Macdonald polynomials

The integral pairing has one polynomial hook factor for each cell of the
three diagrams. The selected input cells and unselected output cells
contribute upper hooks.
-/

noncomputable section

namespace QtSelection.Macdonald

open YoungDiagram

local notation "TaggedCell" => Role × (ℕ × ℕ)

/-- The choice of the upper hook is the same for Macdonald and Jack factors. -/
abbrev usesUpperMacdonaldHook (S : Finset TaggedCell) (p : TaggedCell) : Prop :=
  Jack.usesUpperJackHook S p

/-- The polynomial hook factor assigned to a tagged cell. -/
def assignedMacdonaldHook (T : DiagramTriple) (S : Finset TaggedCell) (p : TaggedCell) : QTPolynomial :=
  let h := hook (T.diagram p.1) p.2
  if usesUpperMacdonaldHook S p then upperPolynomial h else lowerPolynomial h

private def baseHook (T : DiagramTriple) (p : TaggedCell) : QTField :=
  let h := hook (T.diagram p.1) p.2
  if p.1 = .output then hookUpper h else hookLower h

private def selectedCorrection (T : DiagramTriple) (p : TaggedCell) : QTField :=
  let b := hookRatio (hook (T.diagram p.1) p.2)
  if p.1 = .output then b else b⁻¹

private theorem prod_baseHook (T : DiagramTriple) :
    (∏ p ∈ T.taggedCells, baseHook T p) =
      diagramLowerProduct T.left * diagramLowerProduct T.right * diagramUpperProduct T.output := by
  have hRole (r : Role) :
      (∏ p ∈ T.taggedCells.filter (fun p ↦ p.1 = r), baseHook T p) =
      ∏ c ∈ (T.diagram r).cells, baseHook T (r, c) := by
    rw [Jack.taggedCells_filter_role, Finset.prod_map]
    rfl
  rw [Jack.prod_taggedCells_by_role, hRole .left, hRole .right, hRole .output]
  simp [baseHook, diagramLowerProduct, diagramUpperProduct]

private theorem prod_selectedCorrection (T : DiagramTriple) (S : Finset TaggedCell) :
    (∏ p ∈ S, selectedCorrection T p) = T.selectedCellProduct S := by
  have hInput (r : Role) (hr : r ≠ .output) :
      (∏ p ∈ S.filter (fun p ↦ p.1 = r), selectedCorrection T p) =
      (∏ p ∈ S.filter (fun p ↦ p.1 = r), hookRatio (hook (T.diagram p.1) p.2))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p hp ↦ by
      have h : p.1 ≠ .output := fun ho ↦ hr ((Finset.mem_filter.mp hp).2.symm.trans ho)
      simp only [selectedCorrection, h, ite_false]
  have hOutput :
      (∏ p ∈ S.filter (fun p ↦ p.1 = .output), selectedCorrection T p) =
      (∏ p ∈ S.filter (fun p ↦ p.1 = .output), hookRatio (hook (T.diagram p.1) p.2)) :=
    Finset.prod_congr rfl fun p hp ↦ by simp only [selectedCorrection, (Finset.mem_filter.mp hp).2, ite_true]
  rw [Jack.prod_taggedCells_by_role, hInput .left (by decide), hInput .right (by decide), hOutput, DiagramTriple.selectedCellProduct]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

private theorem map_assignedMacdonaldHook (T : DiagramTriple) (S : Finset TaggedCell) (p : TaggedCell) :
    algebraMap QTPolynomial QTField (assignedMacdonaldHook T S p) =
      baseHook T p * (if p ∈ S then selectedCorrection T p else 1) := by
  by_cases ho : p.1 = .output <;> by_cases hs : p ∈ S <;>
    simp [assignedMacdonaldHook, Jack.usesUpperJackHook, baseHook, selectedCorrection, ho, hs,
      hookRatio, hookUpper_ne_zero, hookLower_ne_zero, mul_div_cancel₀] <;> rfl

/-- The hook-normalized Macdonald structure coefficient is the product of
the assigned polynomial factors, mapped to the parameter field. -/
theorem stableStructureCoeff_mul_hook_products_eq_assignedMacdonald (T : DiagramTriple)
    {S : Finset TaggedCell} (hS : S ⊆ T.taggedCells)
    (hProduct : stableStructureCoeff T.left T.right T.output = T.selectedCellProduct S) :
    diagramLowerProduct T.left * diagramLowerProduct T.right * diagramUpperProduct T.output *
      stableStructureCoeff T.left T.right T.output =
      algebraMap QTPolynomial QTField (∏ p ∈ T.taggedCells, assignedMacdonaldHook T S p) := by
  have hFilter : T.taggedCells.filter (fun p ↦ p ∈ S) = S := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hp ↦ ⟨hS hp, hp⟩⟩
  have hCorr :
      (∏ p ∈ S, selectedCorrection T p) =
        ∏ p ∈ T.taggedCells, if p ∈ S then selectedCorrection T p else 1 := by
    rw [← Finset.prod_filter, hFilter]
  rw [hProduct, ← prod_baseHook, ← prod_selectedCorrection, hCorr, ← Finset.prod_mul_distrib, map_prod]
  exact Finset.prod_congr rfl fun p _ ↦ (map_assignedMacdonaldHook T S p).symm

variable {N d e : ℕ}

/-- Every correct selection gives the integral Macdonald pairing as one
polynomial upper or lower hook per tagged cell, with equal counts. -/
theorem genericPairing_multiply_integralMacdonaldP_eq_assigned (h : d + e ≤ N)
    (p : d.Partition) (q : e.Partition) (r : (d + e).Partition) :
    let T : DiagramTriple := ⟨ofPartition p, ofPartition q, ofPartition r⟩
    ∀ {S : Finset TaggedCell}, S ⊆ T.taggedCells →
      stableStructureCoeff T.left T.right T.output = T.selectedCellProduct S →
      KernelJet.genericPairing N (d + e)
        (multiplyHomogeneous N d e (integralMacdonaldP (by omega) p) (integralMacdonaldP (by omega) q))
        (integralMacdonaldP h r) =
          algebraMap QTPolynomial QTField (∏ c ∈ T.taggedCells, assignedMacdonaldHook T S c) ∧
      (T.taggedCells.filter (usesUpperMacdonaldHook S)).card = T.output.card ∧
      (T.taggedCells.filter (fun c ↦ ¬ usesUpperMacdonaldHook S c)).card = T.output.card := by
  intro T S hS hProduct
  refine ⟨?_, Jack.assignedJackHook_card_eq_output_card T hS hProduct⟩
  rw [genericPairing_multiply_integralMacdonaldP h]
  exact stableStructureCoeff_mul_hook_products_eq_assignedMacdonald T hS hProduct

end QtSelection.Macdonald
