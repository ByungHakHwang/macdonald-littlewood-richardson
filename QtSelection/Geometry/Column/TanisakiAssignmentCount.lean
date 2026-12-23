import Mathlib.Data.Fintype.BigOperators

/-!
# Counting finite assignments with prescribed fibre sizes
-/

noncomputable section

namespace QtSelection.Geometry.Column

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- An assignment of labels to rows with prescribed row multiplicities. -/
abbrev FixedFiberAssignment (α : Type*) [Fintype α] {β : Type*} [DecidableEq β] (w : β → ℕ) :=
  {f : α → β // ∀ b, (Finset.univ.filter fun a ↦ f a = b).card = w b}

omit [Fintype β] in
private theorem card_filter_subtype_ne (f : α → β) (a : α) (b : β) :
    (Finset.univ.filter (fun i : {i : α // i ≠ a} ↦ f i.val = b)).card +
      (if f a = b then 1 else 0) = (Finset.univ.filter fun i ↦ f i = b).card := by
  let t : Finset α := Finset.univ.filter fun i ↦ f i = b
  let s : Finset {i : α // i ≠ a} := Finset.univ.filter fun i ↦ f i.val = b
  have hErase : s.card = (t.erase a).card := by
    rw [← Finset.card_map (Function.Embedding.subtype (fun i : α ↦ i ≠ a))]
    congr 1
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply, Finset.mem_erase, s, t]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.property, hi⟩
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  change s.card + (if f a = b then 1 else 0) = t.card
  rw [hErase]
  by_cases hab : f a = b
  · have ha : a ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
    rw [ite_eq_left hab, Finset.card_erase_add_one ha]
  · have ha : a ∉ t := fun h ↦ hab (Finset.mem_filter.mp h).2
    rw [ite_eq_right hab, add_zero, Finset.erase_eq_of_notMem ha]

/-- Fixing a labelled value gives an assignment on the other labels with
one occurrence of that value removed from the prescribed multiplicities. -/
def fixedFiberAssignment_restrict (w : β → ℕ) (a : α) (b : β) (hb : 0 < w b) :
    {f : FixedFiberAssignment α w // f.val a = b} ≃
      FixedFiberAssignment {i : α // i ≠ a} (fun c ↦ w c - if b = c then 1 else 0) where
  toFun f := ⟨fun i ↦ f.val.val i, fun c ↦ by
    have h := card_filter_subtype_ne f.val.val a c
    rw [f.property, f.val.property c] at h
    exact Nat.eq_sub_of_add_eq h⟩
  invFun g := by
    let f (i : α) : β := if h : i = a then b else g.val ⟨i,h⟩
    have ha : f a = b := by simp [f]
    have he : (fun i : {i : α // i ≠ a} ↦ f i.val) = g.val := funext fun i ↦
      dite_eq_right i.property
    refine ⟨⟨f, fun c ↦ ?_⟩, ha⟩
    have h := card_filter_subtype_ne f a c
    have he' : (Finset.univ.filter (fun i : {i : α // i ≠ a} ↦ f i.val = c)) =
        Finset.univ.filter (fun i ↦ g.val i = c) :=
      Finset.filter_congr fun i _ ↦ Iff.of_eq (congrArg (· = c) (congrFun he i))
    rw [he', g.property c, ha] at h
    rw [← h]
    apply Nat.sub_add_cancel
    split
    · rename_i hc
      simpa only [← hc] using (Nat.succ_le_iff.mpr hb)
    · exact Nat.zero_le _
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change (if hi : i = a then b else f.val.val i) = f.val.val i
    split
    · rename_i hi
      simpa only [hi] using f.property.symm
    · rfl
  right_inv g := by
    apply Subtype.ext
    funext i
    change (if hi : i.val = a then b else g.val ⟨i.val,hi⟩) = g.val i
    exact dite_eq_right i.property

/-- The assignment count decomposes by the value at one distinguished index. -/
theorem card_fixedFiberAssignment (w : β → ℕ) (a : α) :
    Fintype.card (FixedFiberAssignment α w) =
      ∑ b : {b : β // 0 < w b}, Fintype.card
        (FixedFiberAssignment {i : α // i ≠ a} (fun c ↦ w c - if b.val = c then 1 else 0)) := by
  classical
  let pick (f : FixedFiberAssignment α w) : {b : β // 0 < w b} :=
    ⟨f.val a, (f.property _).symm ▸
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
  let e := Equiv.sigmaFiberEquiv pick
  rw [← Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro b _
  exact Fintype.card_congr
    ((Equiv.subtypeEquivRight (fun f ↦ Subtype.ext_iff)).trans
      (fixedFiberAssignment_restrict w a b.val b.property))

section Reindex

variable {α' β' : Type*} [Fintype α'] [DecidableEq β']

private def fixedFiberAssignmentMap (e : α ≃ α') (d : β ≃ β') {w : β → ℕ} {v : β' → ℕ}
    (h : ∀ j, v (d j) = w j) (f : FixedFiberAssignment α w) : FixedFiberAssignment α' v :=
  ⟨d ∘ f.val ∘ e.symm, fun j ↦ by
    have he : (Finset.univ.filter (fun i : α' ↦ d (f.val (e.symm i)) = j)).map e.symm.toEmbedding =
        Finset.univ.filter (fun i : α ↦ f.val i = d.symm j) := by
      ext i
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_filter, Finset.mem_univ,
        true_and, Equiv.symm_apply_apply, Equiv.eq_symm_apply]
    have h' := (Finset.card_map _).symm.trans ((congrArg Finset.card he).trans (f.property (d.symm j)))
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h'.trans (h (d.symm j)).symm⟩

/-- Reindex the labels and values of a finite assignment. -/
def fixedFiberAssignment_congr (e : α ≃ α') (d : β ≃ β') {w : β → ℕ} {v : β' → ℕ}
    (h : ∀ j, v (d j) = w j) : FixedFiberAssignment α w ≃ FixedFiberAssignment α' v where
  toFun := fixedFiberAssignmentMap e d h
  invFun := fixedFiberAssignmentMap e.symm d.symm (fun j ↦ by rw [← h, Equiv.apply_symm_apply])
  left_inv f := Subtype.ext (funext fun i ↦ by simp [fixedFiberAssignmentMap])
  right_inv f := Subtype.ext (funext fun i ↦ by simp [fixedFiberAssignmentMap])

end Reindex

end QtSelection.Geometry.Column
