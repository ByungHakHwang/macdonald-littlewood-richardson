import QtSelection.Geometry.Character.MonomialMatchingGraphSupport
import QtSelection.Geometry.Replication.ActualEulerProduct
import QtSelection.Geometry.Replication.ActualTangentReplication
import QtSelection.Geometry.Replication.ActualTangentSubmodule
import QtSelection.Macdonald.EmptyInput

/-!
# Hook exponents and their replication under the geometric inputs

For an LR-one triple the tangent space at the smooth monomial point gives
bounded hook exponents, and stretching replicates them.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.DiagramTriple

open Geometry.Character Geometry.MonomialChart.Atlas Geometry.Replication
open Geometry.HamiltonianFlow LR LR.Horn QtSelection.Macdonald

/-- A positive Littlewood–Richardson coefficient implies containment of both inputs. -/
theorem inputsContained_of_lrCoefficient_pos (T : DiagramTriple)
    (h : 0 < LR.coefficient T.left T.right T.output) : T.InputsContained := by
  have hn : 0 < Nat.card (TauCeti.LRTableau T.left T.output T.right) := h
  have hm : 0 < Nat.card (TauCeti.LRTableau T.right T.output T.left) := by
    change 0 < LR.coefficient T.right T.left T.output
    rwa [← coefficient_comm]
  obtain ⟨u⟩ := (Nat.card_pos_iff.mp hn).1
  obtain ⟨v⟩ := (Nat.card_pos_iff.mp hm).1
  exact ⟨u.val.le, v.val.le⟩

private theorem output_size_of_lrCoefficient_one (T : DiagramTriple)
    (h : LR.coefficient T.left T.right T.output = 1) : T.output.card = T.left.card + T.right.card := by
  by_contra hd
  have hZero := LR.coefficient_eq_zero_of_card_ne hd
  rw [h] at hZero
  exact one_ne_zero hZero

variable (hFlat : ∀ n (hn : 0 < n), Flat (isospectralToHilbert ℂ hn))
variable (hSocle : punctualOrderedFiberSocleOne ℂ) (hCone : ∀ p q, RessayreSufficiency p q)

include hFlat hSocle hCone in
private theorem smooth_graph_lift_of_lrCoefficient_one {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (D : Role → YoungDiagram) (h : GraphDiagramSizes D n m)
    (hOne : LR.coefficient (D .left) (D .right) (D .output) = 1) :
    ∃ z : Spec (CommRingCat.of ℂ) ⟶ globalUnionGraphClosure ℂ hn hm (Nat.add_pos_left hn m),
      z ≫ (globalUnionGraphMap ℂ hn hm (Nat.add_pos_left hn m)).imageι = globalGraphMonomialPoint ℂ D hn hm h ∧
      z (default : PrimeSpectrum ℂ) ∈ (globalUnionGraphClosureToBase ℂ hn hm (Nat.add_pos_left hn m)).smoothLocus := by
  let T : DiagramTriple := ⟨D .left, D .right, D .output⟩
  have hD : D = T.diagram := by funext i; cases i <;> rfl
  revert h hOne
  rw [hD]
  intro h' hOne'
  obtain ⟨hLeft, hRight, hOutput⟩ := h'
  change T.left.card = n at hLeft
  change T.right.card = m at hRight
  subst n
  subst m
  exact monomialGraphSmooth_of_LROne_of_character hSocle hFlat hCone T hn hm hOutput hOne'

include hFlat hSocle hCone in
/-- For positive input sizes, the Euler identity at the smooth monomial point
gives bounded hook exponents of an LR-one coefficient. -/
private theorem exists_bounded_hook_exponents_of_LROne_positive
    (T : DiagramTriple) (hn : 0 < T.left.card) (hm : 0 < T.right.card)
    (hOne : LR.coefficient T.left T.right T.output = 1) :
    ∃ β : Hook →₀ ℤ,
      (∀ a l, -(hookMultiplicity T.left a l : ℤ) - hookMultiplicity T.right a l ≤ β (a, l) ∧
        β (a, l) ≤ hookMultiplicity T.output a l) ∧
      stableStructureCoeff T.left T.right T.output = hookProduct β := by
  let hSizes : GraphDiagramSizes T.diagram T.left.card T.right.card :=
    ⟨rfl, rfl, output_size_of_lrCoefficient_one T hOne⟩
  obtain ⟨z, hz, hs⟩ :=
    smooth_graph_lift_of_lrCoefficient_one hFlat hSocle hCone hn hm T.diagram hSizes hOne
  obtain ⟨V, hV, _⟩ := exists_globalGraphTangentSubmodule_of_smooth ℂ T.diagram hn hm hSizes z hz hs
  let : Flat (isospectralToHilbert ℂ hn) := hFlat _ hn
  let : Flat (isospectralToHilbert ℂ hm) := hFlat _ hm
  let : Flat (isospectralToHilbert ℂ (Nat.add_pos_left hn T.right.card)) := hFlat _ _
  have hEuler := stableStructureCoeff_eq_eulerHookProduct_of_actualSmoothFamily
    ℂ qtComplexEmbedding hSocle hn hm T.diagram hSizes z hz hs V hV
  obtain ⟨β, hBounds, hProduct, _⟩ := T.exists_bounded_hook_exponents_of_euler_identity ℂ V hEuler
  exact ⟨β, hBounds, hProduct⟩

private theorem zero_hook_bounds (T : DiagramTriple) (a l : ℕ) :
    -(hookMultiplicity T.left a l : ℤ) - hookMultiplicity T.right a l ≤ (0 : Hook →₀ ℤ) (a, l) ∧
      (0 : Hook →₀ ℤ) (a, l) ≤ hookMultiplicity T.output a l := by
  rw [Finsupp.zero_apply]
  omega

include hFlat hSocle hCone in
/-- For every LR-one triple the stable coefficient is a hook product whose
exponents lie within the hook multiplicity bounds. -/
theorem exists_bounded_hookProduct_of_LROne
    (T : DiagramTriple) (hOne : LR.coefficient T.left T.right T.output = 1) :
    ∃ β : Hook →₀ ℤ,
      (∀ a l, -(hookMultiplicity T.left a l : ℤ) - hookMultiplicity T.right a l ≤ β (a, l) ∧
        β (a, l) ≤ hookMultiplicity T.output a l) ∧
      stableStructureCoeff T.left T.right T.output = hookProduct β := by
  by_cases hn : 0 < T.left.card
  · by_cases hm : 0 < T.right.card
    · exact exists_bounded_hook_exponents_of_LROne_positive hFlat hSocle hCone T hn hm hOne
    · refine ⟨0, T.zero_hook_bounds, ?_⟩
      rcases T with ⟨D, E, L⟩
      have hE : E = ⊥ := eq_bot_of_card_eq_zero (Nat.eq_zero_of_not_pos hm)
      subst E
      have hL : L = D := LR.output_eq_of_coefficient_bot_right_eq_one hOne
      subst L
      rw [hookProduct_zero]
      exact stableStructureCoeff_bot_right_self D
  · refine ⟨0, T.zero_hook_bounds, ?_⟩
    rcases T with ⟨D, E, L⟩
    have hD : D = ⊥ := eq_bot_of_card_eq_zero (Nat.eq_zero_of_not_pos hn)
    subst D
    have hL : L = E := LR.output_eq_of_coefficient_bot_left_eq_one hOne
    subst L
    rw [hookProduct_zero]
    exact stableStructureCoeff_bot_left_self E

private theorem replicated_product_bot_left (D L : YoungDiagram) (N : ℕ)
    (hOne : LR.coefficient ⊥ D L = 1)
    (β : Hook →₀ ℤ) (hβ : stableStructureCoeff ⊥ D L = hookProduct β) :
    stableStructureCoeff (QtSelection.stretch N ⊥) (QtSelection.stretch N D)
      (QtSelection.stretch N L) = hookProduct (replicateHookTable N β) := by
  have hL : L = D := LR.output_eq_of_coefficient_bot_left_eq_one hOne
  subst L
  rw [stableStructureCoeff_bot_left_self] at hβ
  rw [stretch_bot, stableStructureCoeff_bot_left_self]
  have hZero := hookProduct_eq_one_imp_eq_zero β hβ.symm
  simp [hZero, replicateHookTable, hookProduct_zero]

include hFlat hSocle hCone in
/-- The actual smooth graph tangents give the horizontal replication
formula for every positive stretch factor. -/
theorem stableStructureCoeff_stretch_eq_replicateHookProduct_of_LROne
    (T : DiagramTriple) {N : ℕ} (hN : 0 < N)
    (hOne : LR.coefficient T.left T.right T.output = 1)
    (β : Hook →₀ ℤ) (hβ : stableStructureCoeff T.left T.right T.output = hookProduct β) :
    stableStructureCoeff (QtSelection.stretch N T.left) (QtSelection.stretch N T.right)
      (QtSelection.stretch N T.output) = hookProduct (replicateHookTable N β) := by
  by_cases hn : 0 < T.left.card
  · by_cases hm : 0 < T.right.card
    · let hSizes : GraphDiagramSizes T.diagram T.left.card T.right.card :=
        ⟨rfl, rfl, output_size_of_lrCoefficient_one T hOne⟩
      let Dₙ := fun i ↦ QtSelection.stretch N (T.diagram i)
      let hnₙ := Nat.mul_pos hN hn
      let hmₙ := Nat.mul_pos hN hm
      let hSizesₙ := GraphDiagramSizes.stretch hSizes N
      obtain ⟨z, hz, hs⟩ := smooth_graph_lift_of_lrCoefficient_one hFlat hSocle hCone hn hm T.diagram hSizes hOne
      obtain ⟨zN, hzN, hsN⟩ := smooth_graph_lift_of_lrCoefficient_one hFlat hSocle hCone hnₙ hmₙ Dₙ hSizesₙ
        (LR.coefficient_stretch_eq_one hN hOne)
      obtain ⟨V, W, hV, hW, _, hRep⟩ := exists_replicated_actualGraphTangentSubspaces
        ℂ T.diagram hn hm hSizes hN z zN hz hzN hs hsN
      let : Flat (isospectralToHilbert ℂ hn) := hFlat _ hn
      let : Flat (isospectralToHilbert ℂ hm) := hFlat _ hm
      let : Flat (isospectralToHilbert ℂ (Nat.add_pos_left hn T.right.card)) := hFlat _ _
      let : Flat (isospectralToHilbert ℂ hnₙ) := hFlat _ hnₙ
      let : Flat (isospectralToHilbert ℂ hmₙ) := hFlat _ hmₙ
      let : Flat (isospectralToHilbert ℂ (Nat.add_pos_left hnₙ (N * T.right.card))) := hFlat _ _
      have hOriginal := (stableStructureCoeff_eq_eulerHookProduct_of_actualSmoothMonomial
        ℂ T hn hm hSizes z qtComplexEmbedding hSocle hz hs V hV).2
      have hStretched := stableStructureCoeff_eq_eulerHookProduct_of_actualSmoothFamily
        ℂ qtComplexEmbedding hSocle hnₙ hmₙ Dₙ hSizesₙ zN hzN hsN W hW
      rw [show β = eulerHookTable ℂ T.diagram V from hookProduct_injective (hβ.symm.trans hOriginal)]
      exact hStretched.trans (congrArg hookProduct hRep)
    · rcases T with ⟨D, E, L⟩
      have hE : E = ⊥ := eq_bot_of_card_eq_zero (Nat.eq_zero_of_not_pos hm)
      subst E
      have hRep := replicated_product_bot_left D L N
        ((LR.coefficient_comm D ⊥ L).symm.trans hOne) β
        ((stableStructureCoeff_comm D ⊥ L).symm.trans hβ)
      exact (stableStructureCoeff_comm _ _ _).trans hRep
  · rcases T with ⟨D, E, L⟩
    have hD : D = ⊥ := eq_bot_of_card_eq_zero (Nat.eq_zero_of_not_pos hn)
    subst D
    exact replicated_product_bot_left E L N hOne β hβ

end QtSelection.DiagramTriple
