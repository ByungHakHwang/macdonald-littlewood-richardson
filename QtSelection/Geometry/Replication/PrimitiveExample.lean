import QtSelection.Geometry.Replication.ConditionalExponents
import QtSelection.FirstOrder.UnrestrictedReplication
import QtSelection.FirstOrder.PrimitiveExample
import QtSelection.LR.Horn.Spectra.TwoBlockHornComplete

/-!
# Certified hook factorization of the primitive example

Unstretched first-order data distinguish all but three pairs of hooks. Three
first-order values after doubling resolve the remaining exponents.
-/

namespace QtSelection.Geometry.Replication

open AlgebraicGeometry Character MonomialChart.Atlas YoungDiagram _root_.QtSelection.Macdonald

private abbrev T := FirstOrder.primitiveExample

/-- The complete first-order sequence of the threefold stretch. -/
def primitiveExampleStretchedPhi : ℕ → ℤ
  | 1 | 2 | 3 | 5 | 6 | 18 | 19 | 20 | 21 | 22 | 23 => 1
  | 7 | 8 | 9 | 10 | 14 | 15 | 16 => -1
  | 11 | 12 => -2
  | _ => 0

private def hooks : Finset Hook :=
  {(0,0), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1),
    (4,1), (5,1), (5,2), (6,1), (6,2), (7,2)}

private def exponentValue : Hook → ℤ
  | (0,0) | (1,1) | (2,1) | (5,2) | (6,2) => 1
  | (2,0) | (3,0) => -2
  | (4,1) => -1
  | _ => 0

/-- The eight nonzero hook exponents of the primitive example. -/
noncomputable def primitiveExampleExponents : Hook →₀ ℤ :=
  Finsupp.onFinset hooks (fun h => if h ∈ hooks then exponentValue h else 0) (by
    intro h hn
    by_contra hmem
    exact hn (ite_eq_right hmem))

private theorem hook_mem (r : Role) (c : (T.diagram r).cells) :
    hook (T.diagram r) c ∈ hooks := by
  revert c
  simp only [hook, arm, leg, rowLen_eq_card, colLen_eq_card]
  cases r <;> decide +kernel

private theorem hookMultiplicity_zero (r : Role) {p : Hook} (hp : p ∉ hooks) :
    hookMultiplicity (T.diagram r) p.1 p.2 = 0 := by
  rw [hookMultiplicity, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c hc h
  apply hp
  have hm := hook_mem r ⟨c, hc⟩
  rw [h] at hm
  exact hm

private theorem table_support {β : Hook →₀ ℤ}
    (bounds : ∀ a l, -(hookMultiplicity T.left a l : ℤ) - hookMultiplicity T.right a l ≤ β (a,l) ∧
      β (a,l) ≤ hookMultiplicity T.output a l) :
    β.support ⊆ hooks := by
  rintro ⟨a,l⟩ h
  by_contra hn
  have hb := bounds a l
  rw [← T.diagram_left, ← T.diagram_right, ← T.diagram_output,
    hookMultiplicity_zero .left hn, hookMultiplicity_zero .right hn, hookMultiplicity_zero .output hn] at hb
  exact Finsupp.mem_support_iff.mp h (by omega)

private theorem length_total {β : Hook →₀ ℤ} (hβ : β.support ⊆ hooks) (r : ℕ) :
    FirstOrder.hookLengthExponents β r =
      ∑ p ∈ hooks, if hookDegree p = r then β p else 0 := by
  rw [FirstOrder.hookLengthExponents_apply, Finset.sum_filter]
  apply Finset.sum_subset hβ
  intro p _ h
  simp [Finsupp.notMem_support_iff.mp h]

private theorem replicated_total {β : Hook →₀ ℤ} (hβ : β.support ⊆ hooks) (N r : ℕ) :
    FirstOrder.hookLengthExponents (replicateHookTable N β) r =
      ∑ p ∈ hooks, if N * p.1 + p.2 < r ∧ r ≤ N * p.1 + p.2 + N then β p else 0 := by
  rw [hookLengthExponents_replicateHookTable_eq_intervalSum]
  apply Finset.sum_subset hβ
  intro p _ h
  simp [Finsupp.notMem_support_iff.mp h]

private theorem identify_table {β : Hook →₀ ℤ} (hβ : β.support ⊆ hooks)
    (lengths : ∀ r, FirstOrder.hookLengthExponents β r = FirstOrder.primitiveExamplePhi r)
    (h4 : FirstOrder.hookLengthExponents (replicateHookTable 2 β) 4 = 1)
    (h8 : FirstOrder.hookLengthExponents (replicateHookTable 2 β) 8 = -2)
    (h13 : FirstOrder.hookLengthExponents (replicateHookTable 2 β) 13 = 1) :
    β = primitiveExampleExponents := by
  have e1 := lengths 1
  have e2 := lengths 2
  have e3 := lengths 3
  have e4 := lengths 4
  have e5 := lengths 5
  have e6 := lengths 6
  have e7 := lengths 7
  have e8 := lengths 8
  have e9 := lengths 9
  have e10 := lengths 10
  simp only [length_total hβ, replicated_total hβ] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 h4 h8 h13
  norm_num [hooks, Finset.sum_insert, hookDegree, FirstOrder.primitiveExamplePhi] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 h4 h8 h13
  ext p
  by_cases hp : p ∈ hooks
  · simp only [primitiveExampleExponents, Finsupp.onFinset_apply, hp, ite_true]
    simp only [hooks, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [exponentValue]; omega
  · simp only [primitiveExampleExponents, Finsupp.onFinset_apply, hp, ite_false]
    exact Finsupp.notMem_support_iff.mp fun hm => hp (hβ hm)

variable (hFlat : ∀ (n : ℕ) (hn : 0 < n), Flat (isospectralToHilbert ℂ hn))
  (hSocle : punctualOrderedFiberSocleOne ℂ)

include hFlat hSocle in
/-- The exact stable Macdonald coefficient of the primitive example. -/
theorem primitiveExample_coefficient :
    stableStructureCoeff T.left T.right T.output = hookProduct primitiveExampleExponents := by
  have hStretch := FirstOrder.primitiveExample_twiceStretchedPhi
  obtain ⟨β, hBound, hProduct, -⟩ :=
    T.exists_bounded_hook_exponents_of_LROne hFlat hSocle LR.Horn.ressayreSufficiency FirstOrder.primitiveExample_lrCoefficient
  have hOriginal := stableStructureCoeff_hookLengthExponents _ _ _ _ hProduct
  have hRep := T.stableStructureCoeff_stretch_eq_replicateHookProduct_of_LROne
    hFlat hSocle LR.Horn.ressayreSufficiency (N := 2) (by decide) FirstOrder.primitiveExample_lrCoefficient β hProduct
  have hReplicated := stableStructureCoeff_hookLengthExponents _ _ _ _ hRep
  simp only [DiagramTriple.stretch] at hStretch
  have hL (r : ℕ) : FirstOrder.hookLengthExponents β r = FirstOrder.primitiveExamplePhi r := by
    rw [← hOriginal, FirstOrder.diagramPhiTable_apply, FirstOrder.primitiveExample_unstretchedPhi]
  have hR (r : ℕ) : FirstOrder.hookLengthExponents (replicateHookTable 2 β) r =
      FirstOrder.diagramPhi r (T.stretch 2).left (T.stretch 2).right (T.stretch 2).output := by
    rw [← hReplicated, FirstOrder.diagramPhiTable_apply]
    rfl
  rw [hProduct, identify_table (table_support hBound) hL (by rw [hR]; exact hStretch.1)
    (by rw [hR]; exact hStretch.2.1) (by rw [hR]; exact hStretch.2.2)]

private theorem expectedSupport : primitiveExampleExponents.support ⊆ hooks := by
  intro p hp
  by_contra hn
  exact Finsupp.mem_support_iff.mp hp (by simp [primitiveExampleExponents, hn])

private theorem expectedInterval (r : ℕ) :
    FirstOrder.hookLengthExponents (replicateHookTable 3 primitiveExampleExponents) r = primitiveExampleStretchedPhi r := by
  rw [replicated_total expectedSupport]
  by_cases hr : r ≤ 26
  · have h : ∀ s : Fin 27, (∑ p ∈ hooks, if 3 * p.1 + p.2 < s.val ∧ s.val ≤ 3 * p.1 + p.2 + 3 then
        exponentValue p else 0) = primitiveExampleStretchedPhi s := by decide +kernel
    refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans (h ⟨r, Nat.lt_succ_of_le hr⟩)
    rw [show primitiveExampleExponents p = exponentValue p from ite_eq_left hp]
  · rw [Finset.sum_eq_zero]
    · unfold primitiveExampleStretchedPhi
      split <;> omega
    · intro p hp
      have h : ∀ p : ↥hooks, 3 * p.val.1 + p.val.2 + 3 ≤ 26 := by decide +kernel
      exact ite_eq_right (fun hu => hr (hu.2.trans (h ⟨p, hp⟩)))

include hFlat hSocle in
/-- The executable first-order sequence is exactly the listed sequence of the threefold stretch. -/
theorem primitiveExample_computeStretchedFirstOrder :
    T.computeStretchedFirstOrder = primitiveExampleStretchedPhi := by
  have hRep := T.stableStructureCoeff_stretch_eq_replicateHookProduct_of_LROne hFlat hSocle
    LR.Horn.ressayreSufficiency (N := 3) (by decide) FirstOrder.primitiveExample_lrCoefficient primitiveExampleExponents
    (primitiveExample_coefficient hFlat hSocle)
  have hReplicated := stableStructureCoeff_hookLengthExponents _ _ _ _ hRep
  funext r
  rw [T.computeStretchedFirstOrder_eq, DiagramTriple.stretchedFirstOrder, FirstOrder.primitiveExample_height]
  change FirstOrder.diagramPhi r (QtSelection.stretch 3 T.left) (QtSelection.stretch 3 T.right)
    (QtSelection.stretch 3 T.output) = primitiveExampleStretchedPhi r
  rw [← FirstOrder.diagramPhiTable_apply, hReplicated]
  exact expectedInterval r

end QtSelection.Geometry.Replication
