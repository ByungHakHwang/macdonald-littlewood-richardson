import QtSelection.LR.Horn.Spectra.SchubertPieriCoordinateFrame

/-!
# Nested omitted coordinate rows for the Pieri pencil

In the ordered complement of the original flag pivots, the omitted
window starts immediately above the greatest pivot as long as it fits.
As the available rows above the pivot run out, it becomes the upper
suffix of the complement and grows toward smaller coordinates.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n : ℕ}

/-- The start of the omitted window in the ordered complement. -/
def pieriOmittedStart (size j q : ℕ) : ℕ := min j (size-q)

private def pieriOmittedSlot (size j q : ℕ) (hq : q ≤ size) (i : Fin q) : Fin size :=
  ⟨pieriOmittedStart size j q + i.val,
    (Nat.add_lt_add_left i.isLt _).trans_le (by unfold pieriOmittedStart; omega)⟩

/-- A consecutive omitted window, in the inherited order of the
available coordinates. -/
def pieriOmittedRows (S : Finset (Fin n)) (j q : ℕ) (hq : q ≤ S.card) : Finset (Fin n) :=
  Finset.univ.image (S.orderEmbOfFin rfl ∘ pieriOmittedSlot S.card j q hq)

theorem pieriOmittedRows_subset (S : Finset (Fin n)) (j q : ℕ) (hq : q ≤ S.card) :
    pieriOmittedRows S j q hq ⊆ S := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact S.orderEmbOfFin_mem _ _

@[simp]
theorem card_pieriOmittedRows (S : Finset (Fin n)) (j q : ℕ) (hq : q ≤ S.card) :
    (pieriOmittedRows S j q hq).card = q := by
  rw [pieriOmittedRows, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  refine (S.orderEmbOfFin rfl).injective.comp ?_
  intro i k h
  have hVal := congrArg Fin.val h
  change pieriOmittedStart S.card j q + i.val = pieriOmittedStart S.card j q + k.val at hVal
  exact Fin.ext (Nat.add_left_cancel hVal)

theorem position_mem_pieriOmittedRows_iff (S : Finset (Fin n)) (j q : ℕ)
    (hq : q ≤ S.card) (i : Fin S.card) :
    S.orderEmbOfFin rfl i ∈ pieriOmittedRows S j q hq ↔
      pieriOmittedStart S.card j q ≤ i.val ∧ i.val < pieriOmittedStart S.card j q+q := by
  constructor
  · intro hi
    obtain ⟨k,_,he⟩ := Finset.mem_image.mp hi
    have hEq := congrArg Fin.val ((S.orderEmbOfFin rfl).injective he)
    change pieriOmittedStart S.card j q + k.val = i.val at hEq
    omega
  · rintro ⟨hi₁,hi₂⟩
    let k : Fin q := ⟨i.val-pieriOmittedStart S.card j q,by omega⟩
    refine Finset.mem_image.mpr ⟨k,Finset.mem_univ _,?_⟩
    apply congrArg (S.orderEmbOfFin rfl)
    exact Fin.ext (Nat.add_sub_of_le hi₁)

@[simp]
theorem pieriOmittedRows_zero (S : Finset (Fin n)) (j : ℕ) (h₀ : 0 ≤ S.card) :
    pieriOmittedRows S j 0 h₀ = ∅ :=
  Finset.card_eq_zero.mp (card_pieriOmittedRows S j 0 h₀)

private theorem omittedStart_bounds (size j q : ℕ) :
    pieriOmittedStart size j (q+1) ≤ pieriOmittedStart size j q ∧
      pieriOmittedStart size j q ≤ pieriOmittedStart size j (q+1)+1 := by
  unfold pieriOmittedStart
  omega

/-- Increasing the window size preserves every previously omitted row. -/
theorem pieriOmittedRows_subset_succ (S : Finset (Fin n)) (j q : ℕ) (hq : q+1 ≤ S.card) :
    pieriOmittedRows S j q (q.le_succ.trans hq) ⊆ pieriOmittedRows S j (q+1) hq := by
  intro x hx
  have hS := pieriOmittedRows_subset S j q (q.le_succ.trans hq) hx
  have hRange : x ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hS
  obtain ⟨i,rfl⟩ := hRange
  have ⟨h₁,h₂⟩ := omittedStart_bounds S.card j q
  rw [position_mem_pieriOmittedRows_iff] at hx ⊢
  omega

/-- At a successive stage exactly one additional row has been omitted. -/
theorem exists_pieriOmittedRows_succ_eq_insert (S : Finset (Fin n)) (j q : ℕ) (hq : q+1 ≤ S.card) :
    ∃ r ∈ S, r ∉ pieriOmittedRows S j q (q.le_succ.trans hq) ∧
      pieriOmittedRows S j (q+1) hq = insert r (pieriOmittedRows S j q (q.le_succ.trans hq)) := by
  let O := pieriOmittedRows S j q (q.le_succ.trans hq)
  let O' := pieriOmittedRows S j (q+1) hq
  have hSub : O ⊆ O' := pieriOmittedRows_subset_succ S j q hq
  have hOne : (O' \ O).card = 1 := by
    rw [Finset.card_sdiff_of_subset hSub, card_pieriOmittedRows, card_pieriOmittedRows, Nat.add_sub_cancel_left]
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hOne
  have hr' : r ∈ O' \ O := hr.symm ▸ Finset.mem_singleton_self r
  refine ⟨r,pieriOmittedRows_subset S j (q+1) hq (Finset.mem_sdiff.mp hr').1,(Finset.mem_sdiff.mp hr').2,?_⟩
  change O' = insert r O
  rw [← Finset.singleton_union, ← hr, Finset.sdiff_union_of_subset hSub]

/-- At saturation the surviving rows precede every omitted row. This
also applies when the window first exactly reaches the upper end. -/
theorem lt_of_mem_supported_of_mem_pieriOmittedRows_at_saturation (S : Finset (Fin n)) (j q : ℕ)
    (hq : q ≤ S.card) (hSat : S.card-q ≤ j) {x y : Fin n}
    (hx : x ∈ S \ pieriOmittedRows S j q hq) (hy : y ∈ pieriOmittedRows S j q hq) : x < y := by
  obtain ⟨hxS,hxO⟩ := Finset.mem_sdiff.mp hx
  have hyS := pieriOmittedRows_subset S j q hq hy
  have hxR : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hxS
  have hyR : y ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hyS
  obtain ⟨i,rfl⟩ := hxR
  obtain ⟨k,rfl⟩ := hyR
  rw [position_mem_pieriOmittedRows_iff, pieriOmittedStart, min_eq_right hSat] at hxO hy
  apply (S.orderEmbOfFin rfl).strictMono
  change i.val < k.val
  have hi : i.val < S.card := i.isLt
  omega

theorem monotone_pieriCoordinateCut (S : Finset (Fin n)) : Monotone (pieriCoordinateCut S) := by
  intro a b hab
  apply Finset.card_le_card
  intro r hr
  obtain ⟨hrS,hrA⟩ := Finset.mem_filter.mp hr
  exact Finset.mem_filter.mpr ⟨hrS,hrA.trans_le hab⟩

theorem pieriCoordinateCut_add_card_above_eq (S : Finset (Fin n)) (a : Fin n)
    (hAbove : ∀ x, a < x → x ∈ S) :
    pieriCoordinateCut S (a.val+1) + (n-1-a.val) = S.card := by
  have hSet : S.filter (fun x ↦ ¬ x.val < a.val+1) = Finset.Ioi a := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ioi]
    change (x ∈ S ∧ ¬ x.val < a.val+1) ↔ a.val < x.val
    exact ⟨fun h ↦ by omega, fun h ↦ ⟨hAbove x h,by omega⟩⟩
  rw [← Fin.card_Ioi, ← hSet]
  exact Finset.card_filter_add_card_filter_not _

private theorem pieriCoordinateCut_eq_add_gap (S : Finset (Fin n)) (a x : Fin n)
    (hAbove : ∀ y, a < y → y ∈ S) (hx : a < x) :
    pieriCoordinateCut S x.val = pieriCoordinateCut S (a.val+1) + (x.val-a.val-1) := by
  let A := S.filter (fun y ↦ y.val < a.val+1)
  let T := Finset.Ioo a x
  have hEq : S.filter (fun y ↦ y.val < x.val) = A ∪ T := by
    ext y
    simp only [A,T,Finset.mem_filter,Finset.mem_union,Finset.mem_Ioo]
    change (y ∈ S ∧ y.val < x.val) ↔
      (y ∈ S ∧ y.val < a.val+1) ∨ (a.val < y.val ∧ y.val < x.val)
    change a.val < x.val at hx
    constructor
    · intro h
      by_cases hy : y.val < a.val+1
      · exact Or.inl ⟨h.1,hy⟩
      · exact Or.inr ⟨by omega,h.2⟩
    · rintro (h | h)
      · exact ⟨h.1,by omega⟩
      · exact ⟨hAbove y h.1,h.2⟩
  have hDis : Disjoint A T := by
    refine Finset.disjoint_left.mpr fun y hy hT ↦ ?_
    have h₁ := (Finset.mem_filter.mp hy).2
    have h₂ : a.val < y.val := (Finset.mem_Ioo.mp hT).1
    omega
  change (S.filter (fun y ↦ y.val < x.val)).card = _
  rw [hEq,Finset.card_union_of_disjoint hDis,Fin.card_Ioo]
  rfl

/-- Before saturation the omitted rows are precisely the consecutive
ambient coordinates immediately above the pivot. -/
theorem mem_pieriOmittedRows_iff_of_fit (S : Finset (Fin n)) (a : Fin n)
    (hAbove : ∀ x, a < x → x ∈ S) (q : ℕ) (hq : q ≤ S.card) (hFit : q ≤ n-1-a.val) (x : Fin n) :
    x ∈ pieriOmittedRows S (pieriCoordinateCut S (a.val+1)) q hq ↔ a < x ∧ x.val ≤ a.val+q := by
  let j := pieriCoordinateCut S (a.val+1)
  have hStart : pieriOmittedStart S.card j q = j := by
    have hSum := pieriCoordinateCut_add_card_above_eq S a hAbove
    change j + (n-1-a.val) = S.card at hSum
    exact min_eq_left (by omega)
  have hMem (i : Fin S.card) (hi : S.orderEmbOfFin rfl i = x) :
      x ∈ pieriOmittedRows S j q hq ↔ j ≤ i.val ∧ i.val < j+q := by
    rw [← hi,position_mem_pieriOmittedRows_iff,hStart]
  have hCut (i : Fin S.card) (hi : S.orderEmbOfFin rfl i = x) : pieriCoordinateCut S x.val = i.val := by
    subst x
    exact card_filter_lt_position S i
  change x ∈ pieriOmittedRows S j q hq ↔ _
  constructor
  · intro hx
    have hS := pieriOmittedRows_subset S j q hq hx
    have hR : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hS
    obtain ⟨i,hi⟩ := hR
    have ⟨hLow,hHigh⟩ := (hMem i hi).mp hx
    have hXA : a < x := by
      by_contra h
      have hLe : x.val ≤ a.val := le_of_not_gt h
      have hMono := monotone_pieriCoordinateCut S (Nat.add_le_add_right hLe 1)
      rw [pieriCoordinateCut_succ_of_mem S hS,hCut i hi] at hMono
      change i.val+1 ≤ j at hMono
      omega
    have hEq := pieriCoordinateCut_eq_add_gap S a x hAbove hXA
    rw [hCut i hi] at hEq
    change i.val = j + (x.val-a.val-1) at hEq
    change a.val < x.val at hXA
    exact ⟨hXA,by omega⟩
  · rintro ⟨hXA,hLe⟩
    have hS := hAbove x hXA
    have hR : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hS
    obtain ⟨i,hi⟩ := hR
    have hEq := pieriCoordinateCut_eq_add_gap S a x hAbove hXA
    rw [hCut i hi] at hEq
    change i.val = j + (x.val-a.val-1) at hEq
    change a.val < x.val at hXA
    exact (hMem i hi).mpr ⟨by omega,by omega⟩

/-- In the saturated case every supported row is below the omitted
upper suffix. -/
theorem lt_of_mem_pieriOmittedRows_of_sat (S : Finset (Fin n)) (a : Fin n)
    (hAbove : ∀ x, a < x → x ∈ S) (q : ℕ) (hq : q ≤ S.card) (hSat : n-1-a.val ≤ q)
    {x y : Fin n} (hx : x ∈ S \ pieriOmittedRows S (pieriCoordinateCut S (a.val+1)) q hq)
    (hy : y ∈ pieriOmittedRows S (pieriCoordinateCut S (a.val+1)) q hq) : x < y := by
  have hSum := pieriCoordinateCut_add_card_above_eq S a hAbove
  exact lt_of_mem_supported_of_mem_pieriOmittedRows_at_saturation S _ q hq (by omega) hx hy

end QtSelection.LR.Horn
