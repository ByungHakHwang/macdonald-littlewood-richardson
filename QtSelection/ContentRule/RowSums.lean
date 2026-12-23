import QtSelection.ContentRule.RowSumsGluing
import QtSelection.ContentRule.RowSpaces
import QtSelection.ContentRule.RightProjections

/-!
# Row spaces of a row sum

If `U` and `V` have positive Littlewood–Richardson coefficients and their row sum `S` is LR-one,
then `U` and `V` are LR-one and the row spaces of `S` are the sums of the intersections of the row
spaces of `U` and `V`.
-/

noncomputable section

namespace QtSelection.ContentRule

open Module Finset Geometry.Replication

/-- The summands of a row sum with coefficient one have coefficient one. -/
theorem coefficient_eq_one_of_rowSum {S U V : DiagramTriple}
    (hS : ∀ r i, (S.diagram r).rowLen i = (U.diagram r).rowLen i + (V.diagram r).rowLen i)
    (hU : 0 < LR.coefficient U.left U.right U.output)
    (hV : 0 < LR.coefficient V.left V.right V.output)
    (hOne : LR.coefficient S.left S.right S.output = 1) :
    LR.coefficient U.left U.right U.output = 1 ∧ LR.coefficient V.left V.right V.output = 1 := by
  let D (b : Bool) : DiagramTriple := if b then U else V
  have hsum (r : Role) : LR.rowSum univ (fun b ↦ (D b).diagram r) = S.diagram r :=
    YoungDiagram.rowLen_injective <| funext fun i ↦ by
      rw [LR.rowLen_rowSum, Fintype.sum_bool, hS]
      rfl
  have hpos (b : Bool) (_ : b ∈ univ) :
      0 < LR.coefficient (D b).left (D b).right (D b).output := by
    cases b
    · exact hV
    · exact hU
  have h1 := (congr (congr (congrArg _ (hsum .left)) (hsum .right)) (hsum .output)).trans hOne
  exact ⟨LR.local_coefficient_eq_one_of_rowSum univ (fun b ↦ (D b).left) (fun b ↦ (D b).right)
      (fun b ↦ (D b).output) hpos h1 (mem_univ true),
    LR.local_coefficient_eq_one_of_rowSum univ (fun b ↦ (D b).left) (fun b ↦ (D b).right)
      (fun b ↦ (D b).output) hpos h1 (mem_univ false)⟩

/-- The row spaces of a row sum are the sums of the intersections of the row spaces of the
summands. -/
theorem rowSpace_rowSum {S U V : DiagramTriple}
    (hS : ∀ r i, (S.diagram r).rowLen i = (U.diagram r).rowLen i + (V.diagram r).rowLen i)
    (hU : 0 < LR.coefficient U.left U.right U.output)
    (hV : 0 < LR.coefficient V.left V.right V.output)
    (hOne : LR.coefficient S.left S.right S.output = 1) {N : ℕ}
    (hN : ∀ r, (S.diagram r).colLen 0 ≤ N) (l j : ℕ) :
    rowSpace ℂ S (graphTangentSpace S) N l j =
      chainSum (rowSpace ℂ U (graphTangentSpace U) N l)
        (rowSpace ℂ V (graphTangentSpace V) N l) j := by
  obtain ⟨hOneU, hOneV⟩ := coefficient_eq_one_of_rowSum hS hU hV hOne
  have hUS (r : Role) (k : ℕ) : (U.diagram r).rowLen k ≤ (S.diagram r).rowLen k := by
    rw [hS]; omega
  have hVS (r : Role) (k : ℕ) : (V.diagram r).rowLen k ≤ (S.diagram r).rowLen k := by
    rw [hS]; omega
  set D := ∑ r, (S.diagram r).rowLen 0
  set M := D + D + j
  have hD (T : DiagramTriple) (hT : ∀ r k, (T.diagram r).rowLen k ≤ (S.diagram r).rowLen k)
      (r : Role) : (T.diagram r).rowLen 0 ≤ D :=
    (hT r 0).trans (single_le_sum (f := fun r ↦ (S.diagram r).rowLen 0)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ r))
  have hNT (T : DiagramTriple) (hT : ∀ r k, (T.diagram r).rowLen k ≤ (S.diagram r).rowLen k)
      (r : Role) : (T.diagram r).colLen 0 ≤ N :=
    (colLen_le_of_rowLen_le (hT r)).trans (hN r)
  have hanti (T : DiagramTriple) (hOneT : LR.coefficient T.left T.right T.output = 1) :
      Antitone (rowSpace ℂ T (graphTangentSpace T) N l) :=
    antitone_nat_of_succ_le fun _ ↦ rowSpace_succ_le ℂ (graphTangentSpace T)
      (fun _ hφ ↦ X_smul_mem_graphTangentSpace hOneT hφ) N
  have hbot (T : DiagramTriple) (hT : ∀ r k, (T.diagram r).rowLen k ≤ (S.diagram r).rowLen k) :
      rowSpace ℂ T (graphTangentSpace T) N l (D + 1) = ⊥ := by
    rw [← Submodule.finrank_eq_zero, finrank_rowSpace ℂ (graphTangentSpace T) (hNT T hT) D l,
      lowerHookSectorRank, tangentFamilySector_eq_bot_of_lt (hD T hT) (by push_cast; omega),
      inf_bot_eq, finrank_bot, zero_add, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ h
    have := (T.diagram p.1).rowLen_anti 0 p.2 (Nat.zero_le _)
    have := hD T hT p.1
    omega
  have hsum (T : DiagramTriple) (hOneT : LR.coefficient T.left T.right T.output = 1)
      (hT : ∀ r k, (T.diagram r).rowLen k ≤ (S.diagram r).rowLen k) :
      ∑ a ∈ range M, finrank ℂ (rowSpace ℂ T (graphTangentSpace T) N l (a + 1)) =
        finrank ℂ (coordSpace T ⊓ blockSpace (ydeg T) l : Submodule ℂ (Coord T → ℂ)) +
          ∑ p : Role × Fin N,
            ((T.diagram p.1).rowLen p.2 - (T.diagram p.1).rowLen (p.2 + l)) := by
    simp only [finrank_rowSpace ℂ (graphTangentSpace T) (hNT T hT), Finset.sum_add_distrib]
    rw [finrank_ydeg_eq_sum hOneT (M := M) (fun r ↦ (hD T hT r).trans (by omega)) l,
      sum_card_le _ fun p ↦ ?_]
    have := (T.diagram p.1).rowLen_anti 0 p.2 (Nat.zero_le _)
    have := hD T hT p.1
    omega
  refine eq_chainSum (hanti U hOneU) (hanti V hOneV) (rowSpace_zero ℂ _ N l)
    (rowSpace_zero ℂ _ N l) (hbot U hUS) (hbot V hVS) (M := M) (by omega)
    (fun j ↦ iSup₂_le fun p hp ↦ hp ▸ inf_le_rowSpace hS hOneU hOneV hOne hN l p.1 p.2) ?_
    (by omega)
  rw [hsum S hOne fun _ _ ↦ le_rfl, hsum U hOneU hUS, hsum V hOneV hVS,
    ← finrank_ydeg_add hS hOneU hOneV hOne l]
  have hL : ∑ p : Role × Fin N,
      ((S.diagram p.1).rowLen p.2 - (S.diagram p.1).rowLen (p.2 + l)) =
        ∑ p : Role × Fin N, ((U.diagram p.1).rowLen p.2 - (U.diagram p.1).rowLen (p.2 + l)) +
          ∑ p : Role × Fin N, ((V.diagram p.1).rowLen p.2 - (V.diagram p.1).rowLen (p.2 + l)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have := (U.diagram p.1).rowLen_anti p.2 (p.2 + l) (Nat.le_add_right _ _)
    have := (V.diagram p.1).rowLen_anti p.2 (p.2 + l) (Nat.le_add_right _ _)
    rw [hS, hS]
    omega
  rw [hL]
  ring

end QtSelection.ContentRule
