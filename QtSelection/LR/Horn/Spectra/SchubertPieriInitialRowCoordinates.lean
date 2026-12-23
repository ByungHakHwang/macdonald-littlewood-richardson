import QtSelection.LR.Horn.Spectra.SchubertPieriInitialRowOrder

/-!
# Branch coordinates for the fixed initial row frame

The omitted coordinates comprise the original pivots and the added
omissions. Ordering the original pivots by a chosen branch puts its
old changed pivot first among the residual equations.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p m d q : ℕ}

/-- The disjoint original pivots and extra deletions enumerate precisely
the omitted head-coordinate rows after reversal. -/
def initialPieriOmissionLabels (a : Fin p → Fin n) (ha : Function.Injective a)
    (O : Finset (Fin n)) (hO : Disjoint (Finset.univ.image a) O) :
    Fin p ⊕ O ≃ ↥(((Finset.univ.image a) ∪ O).map Fin.revPerm.toEmbedding) := by
  classical
  let g : Fin p ⊕ O → Fin n := Sum.elim a Subtype.val
  have hMem (x : Fin p ⊕ O) : (g x).rev ∈ ((Finset.univ.image a) ∪ O).map Fin.revPerm.toEmbedding := by
    apply Finset.mem_map.mpr
    refine ⟨g x,?_,rfl⟩
    rcases x with i | r
    · exact Finset.mem_union_left O (Finset.mem_image_of_mem a (Finset.mem_univ i))
    · exact Finset.mem_union_right _ r.property
  let f (x : Fin p ⊕ O) :
      ↥(((Finset.univ.image a) ∪ O).map Fin.revPerm.toEmbedding) := ⟨(g x).rev,hMem x⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    have hv : g x = g y := Fin.rev_injective (congrArg Subtype.val he)
    rcases x with i | r <;> rcases y with j | s
    · exact congrArg Sum.inl (ha hv)
    · change a i = s.val at hv
      have hs : a i ∈ O := by rw [hv]; exact s.property
      exact (Finset.disjoint_left.mp hO (Finset.mem_image_of_mem a (Finset.mem_univ i)) hs).elim
    · change r.val = a j at hv
      have hr : a j ∈ O := by rw [← hv]; exact r.property
      exact (Finset.disjoint_left.mp hO (Finset.mem_image_of_mem a (Finset.mem_univ j)) hr).elim
    · exact congrArg Sum.inr (Subtype.ext hv)
  · rintro ⟨y,hy⟩
    obtain ⟨z,hz,hzy⟩ := Finset.mem_map.mp hy
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨.inl i,Subtype.ext hzy⟩
    · exact ⟨.inr ⟨z,h⟩,Subtype.ext hzy⟩

/-- In a fixed permuted initial frame, each adjacent relative branch
admits row readers aligned with its unchanged pivot columns, old
changed pivot, and extra deleted coordinates. -/
theorem exists_initialPieriOmittedRowCoordinates (a : Fin p → Fin n) (ha : Function.Injective a)
    (O : Finset (Fin n)) (hO : Disjoint (Finset.univ.image a) O)
    (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, σ i ∈ ((Finset.univ.image a) ∪ O).map Fin.revPerm.toEmbedding ↔ i ∉ spectralPrefix n q)
    (c : Fin m ⊕ Unit ≃ Fin p) (b : Unit ⊕ O ≃ Fin d) :
    ∃ e : Fin m ⊕ Fin d ≃ PieriOmittedRow n q,
      (∀ i, σ (e (.inl i)).val = (a (c (.inl i))).rev) ∧
      σ (e (.inr (b (.inl ())))).val = (a (c (.inr ()))).rev ∧
      ∀ r : O, σ (e (.inr (b (.inr r)))).val = r.val.rev := by
  let D := ((Finset.univ.image a) ∪ O).map Fin.revPerm.toEmbedding
  let h := ((Equiv.refl (Fin m)).sumCongr b.symm).trans
    ((Equiv.sumAssoc (Fin m) Unit O).symm.trans (c.sumCongr (Equiv.refl O)))
  let k := h.trans (initialPieriOmissionLabels a ha O hO)
  let e := initialPieriOmittedRows D σ hσ k
  refine ⟨e,fun i ↦ ?_,?_,fun r ↦ ?_⟩
  · rw [initialPieriOmittedRows_apply]
    rfl
  · rw [initialPieriOmittedRows_apply]
    have hh : h (.inr (b (.inl ()))) = .inl (c (.inr ())) := by simp [h]
    change (initialPieriOmissionLabels a ha O hO (h (.inr (b (.inl ()))))).val = _
    rw [hh]
    rfl
  · rw [initialPieriOmittedRows_apply]
    have hh : h (.inr (b (.inr r))) = .inr r := by simp [h]
    change (initialPieriOmissionLabels a ha O hO (h (.inr (b (.inr r))))).val = _
    rw [hh]
    rfl

end QtSelection.LR.Horn
