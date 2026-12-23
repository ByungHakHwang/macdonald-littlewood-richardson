import QtSelection.Factorization.SelectedHooks

/-!
# Selections with prescribed hook counts

Every signed hook table between the multiplicities of the two inputs, with a
minus sign, and those of the output is the table of a set of cells.
-/

namespace QtSelection.DiagramTriple

private theorem card_tagged_hook (T : DiagramTriple) (r : Role) (h : Hook) :
    (T.taggedCells.filter fun p ↦ p.1 = r ∧ hook (T.diagram p.1) p.2 = h).card =
      hookMultiplicity (T.diagram r) h.1 h.2 := by
  symm
  unfold hookMultiplicity
  refine Finset.card_bij (fun c _ ↦ (r, c)) ?_ ?_ ?_
  · intro c hc
    obtain ⟨hc, hh⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr
      ⟨(T.mem_taggedCells r c).mpr ((YoungDiagram.mem_cells c).mp hc), rfl, hh⟩
  · intro c _ d _ h
    exact congrArg Prod.snd h
  · rintro ⟨s, c⟩ hp
    obtain ⟨hc, hs, hh⟩ := Finset.mem_filter.mp hp
    change s = r at hs
    subst s
    exact ⟨c, Finset.mem_filter.mpr
      ⟨(YoungDiagram.mem_cells c).mpr ((T.mem_taggedCells r c).mp hc), hh⟩, rfl⟩

private theorem exists_hook_choice (T : DiagramTriple) (β : Hook →₀ ℤ) (h : Hook)
    (hβ : -(hookMultiplicity T.left h.1 h.2 : ℤ) - hookMultiplicity T.right h.1 h.2 ≤ β h ∧
      β h ≤ hookMultiplicity T.output h.1 h.2) :
    ∃ C ⊆ T.taggedCells.filter (fun p ↦ hook (T.diagram p.1) p.2 = h),
      ((C.filter fun p ↦ p.1 = .output).card : ℤ) - (C.filter fun p ↦ p.1 = .left).card -
        (C.filter fun p ↦ p.1 = .right).card = β h := by
  classical
  let F (r : Role) := T.taggedCells.filter fun p ↦ p.1 = r ∧ hook (T.diagram p.1) p.2 = h
  have hF (r : Role) : (F r).card = hookMultiplicity (T.diagram r) h.1 h.2 := T.card_tagged_hook r h
  have hRole {r s : Role} {C : Finset (Role × (ℕ × ℕ))} (hC : C ⊆ F r) :
      C.filter (fun p ↦ p.1 = s) = if r = s then C else ∅ := by
    split_ifs with hrs
    · exact Finset.filter_true_of_mem fun p hp ↦ (Finset.mem_filter.mp (hC hp)).2.1.trans hrs
    · exact Finset.filter_false_of_mem fun p hp hs ↦
        hrs ((Finset.mem_filter.mp (hC hp)).2.1.symm.trans hs)
  have hSub {r : Role} {C : Finset (Role × (ℕ × ℕ))} (hC : C ⊆ F r) :
      C ⊆ T.taggedCells.filter (fun p ↦ hook (T.diagram p.1) p.2 = h) := fun p hp ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hC hp)).1, (Finset.mem_filter.mp (hC hp)).2.2⟩
  obtain ⟨hLower, hUpper⟩ := hβ
  by_cases hpos : 0 ≤ β h
  · obtain ⟨C, hC, hCard⟩ := Finset.exists_subset_card_eq
      (s := F .output) (n := (β h).toNat) (by rw [hF]; simp only [diagram_output]; omega)
    refine ⟨C, hSub hC, ?_⟩
    simp only [hRole hC, reduceCtorEq, ↓reduceIte, Finset.card_empty]
    omega
  · let k := min (-β h).toNat (hookMultiplicity T.left h.1 h.2)
    obtain ⟨C, hC, hCard⟩ := Finset.exists_subset_card_eq
      (s := F .left) (n := k) (by rw [hF]; exact min_le_right _ _)
    obtain ⟨D, hD, hDCard⟩ := Finset.exists_subset_card_eq
      (s := F .right) (n := (-β h).toNat - k) (by rw [hF]; simp only [diagram_right]; omega)
    refine ⟨C ∪ D, Finset.union_subset (hSub hC) (hSub hD), ?_⟩
    simp only [Finset.filter_union, hRole hC, hRole hD, reduceCtorEq, ↓reduceIte,
      Finset.union_empty, Finset.empty_union, Finset.card_empty]
    omega

/-- A signed hook table within the hook multiplicity bounds is the table of
some set of cells of the three diagrams. -/
theorem exists_selection_of_hook_bounds (T : DiagramTriple) (β : Hook →₀ ℤ)
    (hβ : ∀ a l, -(hookMultiplicity T.left a l : ℤ) - hookMultiplicity T.right a l ≤ β (a, l) ∧
      β (a, l) ≤ hookMultiplicity T.output a l) :
    ∃ S ⊆ T.taggedCells, ∀ a l, (T.selectedHookCount S .output a l : ℤ) -
      T.selectedHookCount S .left a l - T.selectedHookCount S .right a l = β (a, l) := by
  classical
  choose C hC hCount using fun h : Hook ↦ T.exists_hook_choice β h (hβ h.1 h.2)
  let S := T.taggedCells.filter fun p ↦ p ∈ C (hook (T.diagram p.1) p.2)
  refine ⟨S, Finset.filter_subset _ _, fun a l ↦ ?_⟩
  have hS (r : Role) : T.selectedHookCount S r a l = ((C (a, l)).filter fun p ↦ p.1 = r).card := by
    unfold selectedHookCount
    congr 1
    ext ⟨s, c⟩
    simp only [S, Finset.mem_filter]
    constructor
    · rintro ⟨⟨_, hp⟩, rfl, hh⟩
      exact ⟨hh ▸ hp, rfl⟩
    · rintro ⟨hp, rfl⟩
      obtain ⟨hMem, hh⟩ := Finset.mem_filter.mp (hC _ hp)
      exact ⟨⟨hMem, hh.symm ▸ hp⟩, rfl, hh⟩
  rw [hS, hS, hS]
  exact hCount (a, l)

end QtSelection.DiagramTriple
