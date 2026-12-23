import QtSelection.FirstOrder.StanleyExample
import QtSelection.Factorization.SelectedHooks

/-!
# The six hook selections in Stanley's example

The signed hook constraints determine all noncorner cells. The remaining
constraint involves only the six corners.
-/

open QtSelection Macdonald

namespace QtSelection.Examples

private abbrev Cell := Role × (ℕ × ℕ)

private def hooks : Fin 6 → Hook :=
  ![(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (1, 4)]

private def exponents : Fin 6 → ℤ := ![-3, 2, 1, -2, 1, 1]

private def hookCells (r : Role) (h : Hook) : Finset Cell :=
  stanleyExample.taggedCells.filter fun p ↦
    p.1 = r ∧ hook (stanleyExample.diagram r) p.2 = h

private def table : Role → Fin 6 → Finset Cell
  | .left => ![{(.left, (0, 1)), (.left, (2, 0))}, {(.left, (1, 0))},
      ∅, {(.left, (0, 0))}, ∅, ∅]
  | .right => ![{(.right, (0, 1)), (.right, (2, 0))}, {(.right, (1, 0))},
      ∅, {(.right, (0, 0))}, ∅, ∅]
  | .output => ![{(.output, (2, 1)), (.output, (4, 0))}, {(.output, (1, 1)), (.output, (3, 0))},
      {(.output, (0, 1))}, {(.output, (2, 0))}, {(.output, (1, 0))}, {(.output, (0, 0))}]

private theorem hookCells_table : ∀ r : Role, ∀ k : Fin 6, hookCells r (hooks k) = table r k := by
  simp only [hookCells, hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
  decide +kernel

private theorem hook_covered : ∀ p : ↥stanleyExample.taggedCells, ∃ k : Fin 6,
    hook (stanleyExample.diagram p.val.1) p.val.2 = hooks k := by
  simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
  decide +kernel

private theorem exponent_table (k : Fin 6) :
    stanleyExampleExponents (hooks k) = exponents k := by
  fin_cases k <;> simp [stanleyExampleExponents, hooks, exponents]

private theorem exponent_eq_zero {h : Hook} (hh : h ∉ Set.range hooks) :
    stanleyExampleExponents h = 0 := by
  have h0 : (0, 0) ≠ h := fun he ↦ hh ⟨0, he⟩
  have h1 : (0, 1) ≠ h := fun he ↦ hh ⟨1, he⟩
  have h2 : (0, 2) ≠ h := fun he ↦ hh ⟨2, he⟩
  have h3 : (1, 2) ≠ h := fun he ↦ hh ⟨3, he⟩
  have h4 : (1, 3) ≠ h := fun he ↦ hh ⟨4, he⟩
  have h5 : (1, 4) ≠ h := fun he ↦ hh ⟨5, he⟩
  simp [stanleyExampleExponents, h0, h1, h2, h3, h4, h5]

private theorem selectedHookCount_inter {S : Finset Cell} (hS : S ⊆ stanleyExample.taggedCells)
    (r : Role) (h : Hook) :
    stanleyExample.selectedHookCount S r h.1 h.2 = (S ∩ hookCells r h).card := by
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_inter, hookCells]
  change _ ↔ p ∈ S ∧ p ∈ stanleyExample.taggedCells ∧
    p.1 = r ∧ hook (stanleyExample.diagram r) p.2 = h
  exact ⟨fun ⟨hp, hr, hh⟩ ↦ ⟨hp, hS hp, hr, hh⟩, fun ⟨hp, _, hr, hh⟩ ↦ ⟨hp, hr, hh⟩⟩

private theorem hookCells_eq_empty {h : Hook} (hh : h ∉ Set.range hooks) (r : Role) :
    hookCells r h = ∅ := by
  apply Finset.filter_eq_empty_iff.mpr
  intro p hp hpr
  obtain ⟨k, he⟩ := hook_covered ⟨p, hp⟩
  apply hh
  refine ⟨k, he.symm.trans ?_⟩
  simpa only [hpr.1] using hpr.2

private def score (S : Finset Cell) (k : Fin 6) : ℤ :=
  ((S ∩ table .output k).card : ℤ) - (S ∩ table .left k).card - (S ∩ table .right k).card

private def actualScore (S : Finset Cell) (h : Hook) : ℤ :=
  (stanleyExample.selectedHookCount S .output h.1 h.2 : ℤ) -
    stanleyExample.selectedHookCount S .left h.1 h.2 -
    stanleyExample.selectedHookCount S .right h.1 h.2

private theorem actualScore_eq_score {S : Finset Cell} (hS : S ⊆ stanleyExample.taggedCells)
    (k : Fin 6) : actualScore S (hooks k) = score S k := by
  simp only [actualScore, score, selectedHookCount_inter hS, hookCells_table]

private theorem correct_iff_score {S : Finset Cell} (hS : S ⊆ stanleyExample.taggedCells) :
    stanleyExample.selectedCellProduct S =
      stableStructureCoeff stanleyExample.left stanleyExample.right stanleyExample.output ↔
      ∀ k : Fin 6, score S k = exponents k := by
  rw [stanleyExample_stableStructureCoeff, stanleyExample.selectedCellProduct_eq_hookProduct_iff]
  constructor
  · intro h k
    rw [← actualScore_eq_score hS k, ← exponent_table k]
    exact h (hooks k).1 (hooks k).2
  · intro h a l
    change actualScore S (a, l) = stanleyExampleExponents (a, l)
    by_cases hh : (a, l) ∈ Set.range hooks
    · obtain ⟨k, he⟩ := hh
      rw [← he, actualScore_eq_score hS k, exponent_table k]
      exact h k
    · simp [actualScore, selectedHookCount_inter hS _ (a, l), hookCells_eq_empty hh, exponent_eq_zero hh]

private theorem subset_of_card_inter {S G : Finset Cell} (h : G.card ≤ (S ∩ G).card) :
    G ⊆ S :=
  Finset.inter_eq_right.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_right h)

private theorem score_eq_max {S O L R : Finset Cell} :
    ((S ∩ O).card : ℤ) - (S ∩ L).card - (S ∩ R).card = O.card ↔
      O ⊆ S ∧ Disjoint S (L ∪ R) := by
  constructor
  · intro h
    have hO := Finset.card_le_card (Finset.inter_subset_right : S ∩ O ⊆ O)
    refine ⟨subset_of_card_inter (by omega), Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    · exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
  · rintro ⟨hO, hDis⟩
    obtain ⟨hL, hR⟩ := Finset.disjoint_union_right.mp hDis
    rw [Finset.inter_eq_right.mpr hO, Finset.disjoint_iff_inter_eq_empty.mp hL,
      Finset.disjoint_iff_inter_eq_empty.mp hR]
    simp

private theorem score_eq_min {S O L R : Finset Cell} :
    ((S ∩ O).card : ℤ) - (S ∩ L).card - (S ∩ R).card = -(L.card : ℤ) - R.card ↔
      L ∪ R ⊆ S ∧ Disjoint S O := by
  constructor
  · intro h
    have hL := Finset.card_le_card (Finset.inter_subset_right : S ∩ L ⊆ L)
    have hR := Finset.card_le_card (Finset.inter_subset_right : S ∩ R ⊆ R)
    refine ⟨Finset.union_subset (subset_of_card_inter (by omega)) (subset_of_card_inter (by omega)), ?_⟩
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
  · rintro ⟨hI, hO⟩
    rw [Finset.disjoint_iff_inter_eq_empty.mp hO,
      Finset.inter_eq_right.mpr (Finset.subset_union_left.trans hI),
      Finset.inter_eq_right.mpr (Finset.subset_union_right.trans hI)]
    simp

private def requiredAt (k : Fin 6) : Finset Cell :=
  if k = 3 then table .left k ∪ table .right k else table .output k

private def forbiddenAt (k : Fin 6) : Finset Cell :=
  if k = 3 then table .output k else table .left k ∪ table .right k

private theorem noncorner_score_iff (S : Finset Cell) (k : Fin 6) (h0 : k ≠ 0) :
    score S k = exponents k ↔ requiredAt k ⊆ S ∧ Disjoint S (forbiddenAt k) := by
  by_cases h3 : k = 3
  · subst k
    have hh : exponents 3 = -((table .left 3).card : ℤ) - (table .right 3).card := by decide +kernel
    rw [hh]
    exact score_eq_min
  · have hh : exponents k = ((table .output k).card : ℤ) := by
      fin_cases k <;> first | contradiction | decide +kernel
    rw [hh, requiredAt, forbiddenAt, ite_eq_right h3, ite_eq_right h3]
    exact score_eq_max

private def noncornerIndices : Finset (Fin 6) := Finset.univ.erase 0

private theorem mem_noncornerIndices (k : Fin 6) : k ∈ noncornerIndices ↔ k ≠ 0 := by
  simp [noncornerIndices]

private def required : Finset Cell := noncornerIndices.biUnion requiredAt

private def forbidden : Finset Cell := noncornerIndices.biUnion forbiddenAt

private def corners : Finset Cell := table .left 0 ∪ table .right 0 ∪ table .output 0

private theorem score_iff_corner_constraints (S : Finset Cell) :
    (∀ k, score S k = exponents k) ↔
      score S 0 = -3 ∧ required ⊆ S ∧ Disjoint S forbidden := by
  rw [required, Finset.biUnion_subset, forbidden, Finset.disjoint_biUnion_right]
  constructor
  · intro h
    refine ⟨h 0, ?_, ?_⟩
    · intro k hk
      exact ((noncorner_score_iff S k ((mem_noncornerIndices k).mp hk)).mp (h k)).1
    · intro k hk
      exact ((noncorner_score_iff S k ((mem_noncornerIndices k).mp hk)).mp (h k)).2
  · rintro ⟨h0, hR, hF⟩ k
    by_cases hk : k = 0
    · subst k
      exact h0
    · have hki := (mem_noncornerIndices k).mpr hk
      exact (noncorner_score_iff S k hk).mpr ⟨hR k hki, hF k hki⟩

private theorem taggedCells_decomposition :
    stanleyExample.taggedCells = required ∪ corners ∪ forbidden := by decide +kernel

private theorem score_inter_corners (S : Finset Cell) : score (S ∩ corners) 0 = score S 0 := by
  have h (r : Role) : corners ∩ table r 0 = table r 0 := by cases r <;> decide +kernel
  simp only [score, Finset.inter_assoc, h]

private theorem score_union_required (S : Finset Cell) : score (required ∪ S) 0 = score S 0 := by
  have h (r : Role) : required ∩ table r 0 = ∅ := by cases r <;> decide +kernel
  simp only [score, Finset.union_inter_distrib_right, h, Finset.empty_union]

private def cornerSelections : Finset (Finset Cell) :=
  corners.powerset.filter fun C ↦ score C 0 = -3

private theorem cornerSelections_card : cornerSelections.card = 6 := by decide +kernel

/-- All tagged cell subsets whose hook product is Stanley's stable Macdonald coefficient. -/
noncomputable def stanleyExampleCorrectSelections : Finset (Finset Cell) := by
  classical
  exact stanleyExample.taggedCells.powerset.filter fun S ↦
    stanleyExample.selectedCellProduct S =
      stableStructureCoeff stanleyExample.left stanleyExample.right stanleyExample.output

private theorem correctSelections_eq_image :
    stanleyExampleCorrectSelections = cornerSelections.image (fun C ↦ required ∪ C) := by
  ext S
  simp only [stanleyExampleCorrectSelections, cornerSelections, Finset.mem_filter,
    Finset.mem_powerset, Finset.mem_image]
  constructor
  · rintro ⟨hS, hc⟩
    obtain ⟨hs, hReq, hForb⟩ := (score_iff_corner_constraints S).mp ((correct_iff_score hS).mp hc)
    refine ⟨S ∩ corners, ⟨Finset.inter_subset_right, (score_inter_corners S).trans hs⟩, ?_⟩
    ext p
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (hp | ⟨hp, _⟩)
      · exact hReq hp
      · exact hp
    · intro hp
      have htag := hS hp
      rw [taggedCells_decomposition] at htag
      rcases Finset.mem_union.mp htag with h | h
      · exact (Finset.mem_union.mp h).elim Or.inl (fun hh ↦ Or.inr ⟨hp, hh⟩)
      · exact (Finset.disjoint_left.mp hForb hp h).elim
  · rintro ⟨C, ⟨hC, hs⟩, rfl⟩
    have hS : required ∪ C ⊆ stanleyExample.taggedCells := by
      rw [taggedCells_decomposition]
      exact (Finset.union_subset_union (show required ⊆ required from fun _ h ↦ h) hC).trans Finset.subset_union_left
    refine ⟨hS, (correct_iff_score hS).mpr ((score_iff_corner_constraints _).mpr ⟨?_, ?_, ?_⟩)⟩
    · exact (score_union_required C).trans hs
    · exact Finset.subset_union_left
    · exact Finset.disjoint_union_left.mpr
        ⟨by decide +kernel, (by decide +kernel : Disjoint corners forbidden).mono_left hC⟩

/-- Exactly six tagged cell selections give the stable coefficient in Stanley's example. -/
theorem stanleyExample_correctSelections_card : stanleyExampleCorrectSelections.card = 6 := by
  rw [correctSelections_eq_image, Finset.card_image_of_injOn, cornerSelections_card]
  intro C hC D hD h
  have hC' : C ⊆ corners := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
  have hD' : D ⊆ corners := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
  have hd : required ∩ corners = ∅ := by decide +kernel
  have he := congrArg (fun S : Finset Cell ↦ S ∩ corners) h
  simpa only [Finset.union_inter_distrib_right, hd, Finset.empty_union,
    Finset.inter_eq_left.mpr hC', Finset.inter_eq_left.mpr hD'] using he

end QtSelection.Examples
