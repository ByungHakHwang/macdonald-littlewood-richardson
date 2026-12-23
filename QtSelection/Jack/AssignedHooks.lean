import QtSelection.Geometry.Replication.ConditionalExponents
import QtSelection.Jack.HookNorm
import QtSelection.Jack.SelectedHooks

/-!
# Upper and lower Jack hooks from a selection

Multiplying the monic structure coefficient by the two input lower-hook
products and the output upper-hook product gives one factor per tagged cell.
The balance of the selected cells gives equally many hooks of the two kinds.
-/

noncomputable section

namespace QtSelection.Jack

open _root_.QtSelection.Macdonald (stableStructureCoeff stableStructureCoeff_eq_zero_of_card_ne)

local notation "TaggedCell" => Role × (ℕ × ℕ)

/-- Selected inputs and unselected outputs receive upper Jack hooks. -/
def usesUpperJackHook (S : Finset TaggedCell) (p : TaggedCell) : Prop :=
  if p.1 = .output then p ∉ S else p ∈ S

instance usesUpperJackHook_decidable (S : Finset TaggedCell) (p : TaggedCell) :
    Decidable (usesUpperJackHook S p) :=
  inferInstanceAs (Decidable (if p.1 = .output then p ∉ S else p ∈ S))

/-- The Jack hook length assigned to one tagged cell by the selection. -/
def assignedJackHook (T : DiagramTriple) (S : Finset TaggedCell) (p : TaggedCell) : JackField :=
  if usesUpperJackHook S p then jackUpperFactor (hook (T.diagram p.1) p.2)
  else jackLowerFactor (hook (T.diagram p.1) p.2)

/-- Split a product over tagged cells into the two input products and the output product. -/
theorem prod_taggedCells_by_role {M : Type*} [CommMonoid M]
    (D : Finset TaggedCell) (f : TaggedCell → M) :
    (∏ p ∈ D, f p) =
      (∏ p ∈ D.filter (fun p ↦ p.1 = .left), f p) *
        (∏ p ∈ D.filter (fun p ↦ p.1 = .right), f p) *
        (∏ p ∈ D.filter (fun p ↦ p.1 = .output), f p) := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := Prod.fst) (t := Role.all) (fun _ _ ↦ Role.mem_all _) f]
  simp [Role.all, mul_assoc]

private theorem card_by_role (D : Finset TaggedCell) :
    D.card = (D.filter (fun p ↦ p.1 = .left)).card + (D.filter (fun p ↦ p.1 = .right)).card +
      (D.filter (fun p ↦ p.1 = .output)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Role.all) (fun p _ ↦ Role.mem_all p.1)]
  simp [Role.all, add_assoc]

/-- The cells with a fixed role are the cells of its diagram with that tag. -/
theorem taggedCells_filter_role (T : DiagramTriple) (r : Role) :
    T.taggedCells.filter (fun p ↦ p.1 = r) =
      (T.diagram r).cells.map ⟨Prod.mk r, fun _ _ h ↦ congrArg Prod.snd h⟩ := by
  ext ⟨s, c⟩
  simp only [Finset.mem_filter, T.mem_taggedCells, Finset.mem_map]
  constructor
  · rintro ⟨hc, rfl⟩
    exact ⟨c, hc, rfl⟩
  · rintro ⟨b, hc, he⟩
    change (r, b) = (s, c) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨hc, rfl⟩

private theorem filter_selected_role (T : DiagramTriple) {S : Finset TaggedCell}
    (hS : S ⊆ T.taggedCells) (r : Role) :
    (T.taggedCells.filter (fun p ↦ p.1 = r)).filter (fun p ↦ p ∈ S) =
      S.filter (fun p ↦ p.1 = r) := by
  ext p
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨_, hr⟩, hs⟩ ↦ ⟨hs, hr⟩, fun ⟨hs, hr⟩ ↦ ⟨⟨hS hs, hr⟩, hs⟩⟩

private theorem filter_role_prod_mul_selected (T : DiagramTriple) {S : Finset TaggedCell}
    (hS : S ⊆ T.taggedCells) (r : Role) (f g : TaggedCell → JackField) :
    (∏ p ∈ T.taggedCells.filter (fun p ↦ p.1 = r), f p) *
      (∏ p ∈ S.filter (fun p ↦ p.1 = r), g p) =
      ∏ p ∈ T.taggedCells.filter (fun p ↦ p.1 = r), if p ∈ S then f p * g p else f p := by
  have hg : (∏ p ∈ S.filter (fun p ↦ p.1 = r), g p) =
      ∏ p ∈ T.taggedCells.filter (fun p ↦ p.1 = r), if p ∈ S then g p else 1 := by
    rw [← Finset.prod_filter, filter_selected_role T hS r]
  rw [hg, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ by split_ifs <;> simp

private theorem assignedJackHook_input_product (T : DiagramTriple) {S : Finset TaggedCell}
    (hS : S ⊆ T.taggedCells) (r : Role) (hr : r ≠ .output) :
    (∏ p ∈ T.taggedCells.filter (fun p ↦ p.1 = r), assignedJackHook T S p) =
      jackDiagramLowerProduct (T.diagram r) /
        ∏ p ∈ S.filter (fun p ↦ p.1 = r), jackHookRatio (hook (T.diagram p.1) p.2) := by
  have hRatio : (∏ p ∈ S.filter (fun p ↦ p.1 = r), jackHookRatio (hook (T.diagram p.1) p.2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p _ ↦ div_ne_zero (jackLowerFactor_ne_zero _) (jackUpperFactor_ne_zero _)
  apply (eq_div_iff hRatio).2
  rw [filter_role_prod_mul_selected T hS, ← show
    (∏ p ∈ T.taggedCells.filter (fun p ↦ p.1 = r), jackLowerFactor (hook (T.diagram p.1) p.2)) =
      jackDiagramLowerProduct (T.diagram r) by rw [taggedCells_filter_role, Finset.prod_map]; rfl]
  apply Finset.prod_congr rfl
  intro p hp
  have hpRole := (Finset.mem_filter.mp hp).2
  by_cases hs : p ∈ S
  · simp [assignedJackHook, usesUpperJackHook, hpRole, hr, hs, jackHookRatio,
      mul_div_cancel₀ _ (jackUpperFactor_ne_zero _)]
  · simp [assignedJackHook, usesUpperJackHook, hpRole, hr, hs]

private theorem assignedJackHook_output_product (T : DiagramTriple) {S : Finset TaggedCell}
    (hS : S ⊆ T.taggedCells) :
    (∏ p ∈ T.taggedCells.filter (fun p ↦ p.1 = .output), assignedJackHook T S p) =
      jackDiagramUpperProduct T.output *
        ∏ p ∈ S.filter (fun p ↦ p.1 = .output), jackHookRatio (hook (T.diagram p.1) p.2) := by
  rw [← show
    (∏ p ∈ T.taggedCells.filter (fun p ↦ p.1 = .output), jackUpperFactor (hook (T.diagram p.1) p.2)) =
      jackDiagramUpperProduct T.output by rw [taggedCells_filter_role, Finset.prod_map]; rfl,
    filter_role_prod_mul_selected T hS]
  apply Finset.prod_congr rfl
  intro p hp
  have hpRole := (Finset.mem_filter.mp hp).2
  by_cases hs : p ∈ S
  · simp [assignedJackHook, usesUpperJackHook, hpRole, hs, jackHookRatio,
      mul_div_cancel₀ _ (jackUpperFactor_ne_zero _)]
  · simp [assignedJackHook, usesUpperJackHook, hpRole, hs]

/-- The hook-normalized Jack coefficient is the product of the assigned upper
and lower hooks over all cells of the three diagrams. -/
theorem stableJackStructureCoeff_mul_hook_products_eq_assigned (T : DiagramTriple)
    {S : Finset TaggedCell} (hS : S ⊆ T.taggedCells)
    (hProduct : stableStructureCoeff T.left T.right T.output = T.selectedCellProduct S) :
    jackDiagramLowerProduct T.left * jackDiagramLowerProduct T.right * jackDiagramUpperProduct T.output *
      stableJackStructureCoeff T.left T.right T.output =
      ∏ p ∈ T.taggedCells, assignedJackHook T S p := by
  rw [stableJackStructureCoeff_eq_selectedJackCellProduct T S hProduct, selectedJackCellProduct,
    prod_taggedCells_by_role T.taggedCells, assignedJackHook_input_product T hS .left (by decide),
    assignedJackHook_input_product T hS .right (by decide), assignedJackHook_output_product T hS]
  simp only [DiagramTriple.diagram_left, DiagramTriple.diagram_right, div_eq_mul_inv, mul_inv_rev]
  ac_rfl

private theorem filter_upper_role (T : DiagramTriple) (S : Finset TaggedCell) (r : Role) :
    (T.taggedCells.filter (usesUpperJackHook S)).filter (fun p ↦ p.1 = r) =
      (T.taggedCells.filter (fun p ↦ p.1 = r)).filter
        (fun p ↦ if r = .output then p ∉ S else p ∈ S) := by
  ext p
  by_cases hp : p.1 = r
  · simp [Finset.mem_filter, usesUpperJackHook, hp]
  · simp [Finset.mem_filter, hp]

/-- Every valid selection for the Macdonald coefficient assigns an equal
number of upper and lower Jack hooks, both equal to the output size. -/
theorem assignedJackHook_card_eq_output_card (T : DiagramTriple)
    {S : Finset TaggedCell} (hS : S ⊆ T.taggedCells)
    (hProduct : stableStructureCoeff T.left T.right T.output = T.selectedCellProduct S) :
    (T.taggedCells.filter (usesUpperJackHook S)).card = T.output.card ∧
      (T.taggedCells.filter (fun p ↦ ¬ usesUpperJackHook S p)).card = T.output.card := by
  have hSize : T.output.card = T.left.card + T.right.card := by
    by_contra hSize
    have hZero := stableStructureCoeff_eq_zero_of_card_ne T.left T.right T.output hSize
    rw [hProduct, T.selectedCellProduct_eq_hookProduct] at hZero
    exact hookProduct_ne_zero _ hZero
  have hBalance := T.card_balance_of_selectedCellProduct S hProduct
  have hSplit := Finset.card_filter_add_card_filter_not
    (s := T.taggedCells.filter (fun p ↦ p.1 = .output)) (fun p ↦ p ∈ S)
  have hOutputCard : (T.taggedCells.filter (fun p ↦ p.1 = .output)).card = T.output.card := by
    rw [taggedCells_filter_role, Finset.card_map]
    rfl
  rw [filter_selected_role T hS, hOutputCard] at hSplit
  have hUpper := card_by_role (T.taggedCells.filter (usesUpperJackHook S))
  simp only [filter_upper_role, show Role.left ≠ .output by decide, show Role.right ≠ .output by decide,
    ite_true, ite_false, filter_selected_role T hS] at hUpper
  have hUpperCard : (T.taggedCells.filter (usesUpperJackHook S)).card = T.output.card := by
    omega
  refine ⟨hUpperCard, ?_⟩
  have hAll := card_by_role T.taggedCells
  simp only [taggedCells_filter_role, Finset.card_map, DiagramTriple.diagram_left,
    DiagramTriple.diagram_right, DiagramTriple.diagram_output] at hAll
  change T.taggedCells.card = T.left.card + T.right.card + T.output.card at hAll
  have hBoth := Finset.card_filter_add_card_filter_not (s := T.taggedCells) (usesUpperJackHook S)
  omega

end QtSelection.Jack
