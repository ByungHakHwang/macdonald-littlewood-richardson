import QtSelection.Geometry.Polygraph.Arrangements

/-!
# Simultaneous assignment of points to polygraph arrangements
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

variable {ι κ L : Type*} [LinearOrder ι] [Fintype ι]

variable (p : ι → L × L) (q : κ → L × L)

/-- The two coordinate lists agree on the section indexed by an assignment. -/
def AssignmentMatches (f : κ → ι) : Prop := ∀ j, p (f j) = q j

noncomputable def matchingLabels (j : κ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ p i = q j

omit [LinearOrder ι] in
@[simp]
theorem mem_matchingLabels (i : ι) (j : κ) : i ∈ matchingLabels p q j ↔ p i = q j := by
  classical
  simp [matchingLabels]

variable {f : κ → ι} (hf : AssignmentMatches p q f)

/-- Every additional label is assigned to the largest original label with
the same two coordinates. -/
def maximumMatchingAssignment (j : κ) : ι :=
  (matchingLabels p q j).max' ⟨f j, (mem_matchingLabels p q (f j) j).mpr (hf j)⟩

theorem maximumMatchingAssignment_matches : AssignmentMatches p q (maximumMatchingAssignment p q hf) := by
  intro j
  apply (mem_matchingLabels p q _ j).mp
  exact Finset.max'_mem _ _

theorem le_maximumMatchingAssignment {i : ι} {j : κ} (h : p i = q j) :
    i ≤ maximumMatchingAssignment p q hf j :=
  (matchingLabels p q j).le_max' i ((mem_matchingLabels p q i j).mpr h)

theorem maximumMatchingAssignment_eq_of_same_point {i j : κ} (h : q i = q j) :
    maximumMatchingAssignment p q hf i = maximumMatchingAssignment p q hf j := by
  exact le_antisymm
    (le_maximumMatchingAssignment p q hf ((maximumMatchingAssignment_matches p q hf i).trans h))
    (le_maximumMatchingAssignment p q hf ((maximumMatchingAssignment_matches p q hf j).trans h.symm))

variable [Zero L]

/-- The allowed original labels whose horizontal coordinate is zero. -/
noncomputable def horizontalZeroLabels (original : Finset ι) : Finset ι := by
  classical
  exact original.filter fun i ↦ (p i).1 = 0

omit [LinearOrder ι] [Fintype ι] in
@[simp]
theorem mem_horizontalZeroLabels (original : Finset ι) (i : ι) :
    i ∈ horizontalZeroLabels p original ↔ i ∈ original ∧ (p i).1 = 0 := by
  classical
  simp [horizontalZeroLabels]

/-- Among assignments compatible with a point, the maximum assignment leaves
at least as many unused allowed zero coordinates as any other assignment.
The allowed original labels form an initial segment of their order. -/
theorem card_unused_horizontalZeroLabels_le_maximum (original : Finset ι) (added : Finset κ)
    (hInitial : ∀ ⦃i j⦄, i ≤ j → j ∈ original → i ∈ original)
    {g : κ → ι} (hg : AssignmentMatches p q g) :
    (horizontalZeroLabels p original \ added.image g).card ≤
      (horizontalZeroLabels p original \ added.image (maximumMatchingAssignment p q hf)).card := by
  classical
  let Z := horizontalZeroLabels p original
  let fmax := maximumMatchingAssignment p q hf
  let U := Z ∩ added.image fmax
  let V := Z ∩ added.image g
  have exists_j (i : U) : ∃ j, j ∈ added ∧ fmax j = i.val :=
    Finset.mem_image.mp (Finset.mem_inter.mp i.property).2
  let j (i : U) := (exists_j i).choose
  have hj (i : U) : j i ∈ added ∧ fmax (j i) = i.val := (exists_j i).choose_spec
  let map (i : U) : V := ⟨g (j i), by
    apply Finset.mem_inter.mpr
    refine ⟨?_, Finset.mem_image.mpr ⟨j i, (hj i).1, rfl⟩⟩
    have hi := (mem_horizontalZeroLabels p original i.val).mp (Finset.mem_inter.mp i.property).1
    have hle : g (j i) ≤ i.val := by
      rw [← (hj i).2]
      exact le_maximumMatchingAssignment p q hf (hg (j i))
    have hsame : p (g (j i)) = p i.val :=
      (hg (j i)).trans (((maximumMatchingAssignment_matches p q hf (j i)).symm).trans
        (congrArg p (hj i).2))
    exact (mem_horizontalZeroLabels p original _).mpr
      ⟨hInitial hle hi.1, (congrArg Prod.fst hsame).trans hi.2⟩⟩
  have hmap : Function.Injective map := by
    intro i i' h
    have hq : q (j i) = q (j i') := (hg (j i)).symm.trans
      ((congrArg (fun a : V ↦ p a.val) h).trans (hg (j i')))
    exact Subtype.ext ((hj i).2.symm.trans
      ((maximumMatchingAssignment_eq_of_same_point p q hf hq).trans (hj i').2))
  have hcard : U.card ≤ V.card := Finset.card_le_card_of_injective hmap
  have h₁ : (Z \ added.image fmax).card + U.card = Z.card := Finset.card_sdiff_add_card_inter Z _
  have h₂ : (Z \ added.image g).card + V.card = Z.card := Finset.card_sdiff_add_card_inter Z _
  change (Z \ added.image g).card ≤ (Z \ added.image fmax).card
  omega

/-- A coordinate configuration belongs to one of the arrangement components. -/
def IsArrangementPoint (m : ℕ) (original : Finset ι) (added : Finset κ) : Prop :=
  ∃ s : ArrangementSection ι κ m original added,
    AssignmentMatches p q s.val.1 ∧ ∀ i ∈ s.val.2, (p i).1 = 0

omit [Fintype ι] in
theorem isArrangementPoint_of_le_card_unused (hf : AssignmentMatches p q f)
    (m : ℕ) (original : Finset ι) (added : Finset κ)
    (h : m ≤ (horizontalZeroLabels p original \ added.image f).card) :
    IsArrangementPoint p q m original added := by
  let T := horizontalZeroLabels p original \ added.image f
  have hsub : T ⊆ original := fun i hi ↦
    ((mem_horizontalZeroLabels p original i).mp (Finset.mem_sdiff.mp hi).1).1
  have hd : Disjoint T (added.image f) := Finset.disjoint_left.mpr fun _ hi ↦ (Finset.mem_sdiff.mp hi).2
  refine ⟨⟨(f, T), hsub, hd, h⟩, hf, ?_⟩
  exact fun i hi ↦ ((mem_horizontalZeroLabels p original i).mp (Finset.mem_sdiff.mp hi).1).2

/-- Membership in the union of the arranged sections is tested on a single,
canonical matching assignment. -/
theorem isArrangementPoint_iff_maximum (m : ℕ) (original : Finset ι) (added : Finset κ)
    (hInitial : ∀ ⦃i j⦄, i ≤ j → j ∈ original → i ∈ original) :
    IsArrangementPoint p q m original added ↔
      m ≤ (horizontalZeroLabels p original \ added.image (maximumMatchingAssignment p q hf)).card := by
  constructor
  · rintro ⟨s, hfₛ, hz⟩
    have hsub : s.val.2 ⊆ horizontalZeroLabels p original \ added.image s.val.1 := fun i hi ↦
      Finset.mem_sdiff.mpr ⟨(mem_horizontalZeroLabels p original i).mpr ⟨s.property.1 hi, hz i hi⟩,
        Finset.disjoint_left.mp s.property.2.1 hi⟩
    exact (s.property.2.2.trans (Finset.card_le_card hsub)).trans
      (card_unused_horizontalZeroLabels_le_maximum p q hf original added hInitial hfₛ)
  · exact isArrangementPoint_of_le_card_unused p q (maximumMatchingAssignment_matches p q hf) m original added

/-- Two arranged unions with initial sets of original labels intersect in
the components that admit a single common assignment. -/
theorem and_isArrangementPoint_iff_exists_sharedAssignment
    (m₁ m₂ : ℕ) (original₁ original₂ : Finset ι) (added₁ added₂ : Finset κ)
    (h₁ : ∀ ⦃i j⦄, i ≤ j → j ∈ original₁ → i ∈ original₁)
    (h₂ : ∀ ⦃i j⦄, i ≤ j → j ∈ original₂ → i ∈ original₂) :
    IsArrangementPoint p q m₁ original₁ added₁ ∧ IsArrangementPoint p q m₂ original₂ added₂ ↔
      ∃ g : κ → ι, AssignmentMatches p q g ∧
        m₁ ≤ (horizontalZeroLabels p original₁ \ added₁.image g).card ∧
        m₂ ≤ (horizontalZeroLabels p original₂ \ added₂.image g).card := by
  constructor
  · intro h
    obtain ⟨s, hmatches, _⟩ := h.1
    refine ⟨maximumMatchingAssignment p q hmatches, maximumMatchingAssignment_matches p q hmatches, ?_, ?_⟩
    · exact (isArrangementPoint_iff_maximum p q hmatches m₁ original₁ added₁ h₁).mp h.1
    · exact (isArrangementPoint_iff_maximum p q hmatches m₂ original₂ added₂ h₂).mp h.2
  · rintro ⟨g, hg, hleft, hright⟩
    exact ⟨isArrangementPoint_of_le_card_unused p q hg m₁ original₁ added₁ hleft,
      isArrangementPoint_of_le_card_unused p q hg m₂ original₂ added₂ hright⟩

end QtSelection.Geometry.Polygraph
