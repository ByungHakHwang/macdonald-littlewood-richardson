import QtSelection.LR.Horn.Spectra.ReducibleNormalForm

/-!
# A chosen order for ties in a spectral split

Ordering equal eigenvalues by block and then by their positions gives a
spectral interleaving with every left occurrence preceding the equal right
occurrences. Its eigenvalue readings remain the original sorted readings.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p q : ℕ} {s : Fin n → ℝ} {a : Fin p → ℝ} {b : Fin q → ℝ}

/-- An interleaving can put left readings first whenever both blocks have
the same eigenvalue. This leaves every distinct ambient reading in place. -/
theorem SortedSpectralInterleaving.exists_left_before_right_ties
    (e : SortedSpectralInterleaving s a b)
    (hs : Antitone s) (ha : Antitone a) (hb : Antitone b) :
    ∃ e' : SortedSpectralInterleaving s a b,
      ∀ i j, a i = b j → e'.index (.inl i) < e'.index (.inr j) := by
  classical
  let value : Fin p ⊕ Fin q → ℝ := Sum.elim a b
  let key : Fin p ⊕ Fin q ↪ (ℝᵒᵈ ×ₗ Fin (p+q)) :=
    ⟨fun z ↦ toLex (OrderDual.toDual (value z), finSumFinEquiv z), by
      intro x y h
      exact finSumFinEquiv.injective (congrArg (fun k ↦ (ofLex k).2) h)⟩
  let D := Finset.univ.map key
  have hc : D.card = n := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_congr e.index, Fintype.card_fin]
  let emb : Fin p ⊕ Fin q ≃ D :=
    Equiv.ofBijective (fun x ↦ ⟨key x, Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun x y h ↦ key.injective (congrArg Subtype.val h), fun z ↦ by
        obtain ⟨x, _, hx⟩ := Finset.mem_map.mp z.property
        exact ⟨x, Subtype.ext hx⟩⟩
  let ix := emb.trans (D.orderIsoOfFin hc).symm.toEquiv
  have hLt (x y : Fin p ⊕ Fin q) :
      ix x < ix y ↔ value y < value x ∨ value x = value y ∧
        finSumFinEquiv x < finSumFinEquiv y := by
    change (D.orderIsoOfFin hc).symm (emb x) < (D.orderIsoOfFin hc).symm (emb y) ↔ _
    rw [OrderIso.lt_iff_lt]
    change key x < key y ↔ _
    exact Prod.Lex.toLex_lt_toLex
  let w : Fin n → ℝ := fun i ↦ value (ix.symm i)
  have hw : Antitone w := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hij
    · rfl
    have he : ix (ix.symm i) < ix (ix.symm j) := by simpa only [Equiv.apply_symm_apply] using hij
    rcases (hLt _ _).mp he with h | ⟨h, _⟩
    · exact h.le
    · exact h.ge
  let perm := ix.symm.trans e.index
  have heqValue (x : Fin p ⊕ Fin q) : value x = s (e.index x) := by
    cases x with
    | inl i => exact congrFun e.left_eq i
    | inr j => exact congrFun e.right_eq j
  have hW : w = s ∘ perm := funext fun i ↦ heqValue (ix.symm i)
  have hPerm : List.Perm (List.ofFn w) (List.ofFn s) := by
    apply Multiset.coe_eq_coe.mp
    rw [← Fin.univ_val_map, ← Fin.univ_val_map, hW, ← Multiset.map_map]
    have hm := congrArg Finset.val (Finset.map_univ_equiv perm)
    rw [Finset.map_val] at hm
    exact congrArg (Multiset.map s) hm
  have hWs : w = s :=
    List.ofFn_injective (List.Perm.eq_of_sortedGE hw.sortedGE_ofFn hs.sortedGE_ofFn hPerm)
  have hSame {m : ℕ} (c : Fin m → ℝ) (hc : Antitone c)
      (x : Fin m → Fin p ⊕ Fin q) (hx : ∀ i, value (x i) = c i)
      (hxIdx : StrictMono fun i ↦ finSumFinEquiv (x i)) :
      StrictMono fun i ↦ ix (x i) := by
    intro i j hij
    apply (hLt _ _).mpr
    rw [hx, hx]
    rcases (hc hij.le).eq_or_lt with h | h
    · exact Or.inr ⟨h.symm, hxIdx hij⟩
    · exact Or.inl h
  have hLeft : StrictMono fun i : Fin p ↦ ix (.inl i) :=
    hSame a ha Sum.inl (fun _ ↦ rfl) (fun _ _ h ↦ h)
  have hRight : StrictMono fun j : Fin q ↦ ix (.inr j) :=
    hSame b hb Sum.inr (fun _ ↦ rfl) (fun _ _ h ↦ Nat.add_lt_add_left h p)
  have hRead (x : Fin p ⊕ Fin q) : value x = s (ix x) := by
    rw [← hWs]
    change value x = value (ix.symm (ix x))
    rw [Equiv.symm_apply_apply]
  refine ⟨⟨ix, hLeft, hRight, funext (fun i ↦ hRead (.inl i)),
    funext (fun j ↦ hRead (.inr j))⟩, ?_⟩
  intro i j he
  apply (hLt _ _).mpr
  exact Or.inr ⟨he, show i.val < p + j.val by omega⟩

end QtSelection.LR.Horn
