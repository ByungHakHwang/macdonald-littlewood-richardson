import Mathlib.Data.Finset.Sort
import QtSelection.ContentRule.Passes
import QtSelection.ContentRule.Traces

/-!
# Occupying cells of one hook

The cells of one hook in the three diagrams are indexed by a finite type with
a role and a content. The block traces of an integer matrix and the two passes
give the number of occupied cells of each content.
-/

namespace QtSelection.ContentRule

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → Role) (c : ι → ℤ)

/-- The contents of the cells in increasing order. -/
def contents : List ℤ := (Finset.univ.image c).sort (· ≤ ·)

/-- The block traces with the numbers of cells of each content. -/
def entries (P : Matrix ι ι ℤ) : List Entry :=
  (contents c).map fun k ↦ ⟨k, (Finset.univ.filter fun s ↦ c s = k).card,
    blockTrace c (lower r c * P * raise r c) k⟩

/-- The first nonzero term of the list is positive. -/
def FirstPositive (d : List ℤ) : Prop := (d.find? (· ≠ 0)).any (0 < ·)

instance (d : List ℤ) : Decidable (FirstPositive d) := by unfold FirstPositive; infer_instance

/-- The number of cells of the same content in earlier diagrams. -/
def before (s : ι) : ℕ := (Finset.univ.filter fun t ↦ c t = c s ∧ (r t).tag < (r s).tag).card

/-- The number of cells of the same content in later diagrams. -/
def after (s : ι) : ℕ := (Finset.univ.filter fun t ↦ c t = c s ∧ (r s).tag < (r t).tag).card

/-- Among the cells of one content with final value `z`, the last `z` cells are
occupied if `z` is less than half of their number, and the first `z` cells if
`z` is greater than half. In the case of equality, the sign of the first
nonzero term of the content and `d` decides. -/
def Occupied (d : List ℤ) (P : Matrix ι ι ℤ) (s : ι) : Prop :=
  ∃ e ∈ finalValues (entries r c P), e.content = c s ∧
    if 2 * e.value < e.bound ∨ (2 * e.value = e.bound ∧ FirstPositive (e.content :: d))
      then after r c s < e.value else before r c s < e.value

instance (d : List ℤ) (P : Matrix ι ι ℤ) : DecidablePred (Occupied r c d P) :=
  fun s ↦ by unfold Occupied; infer_instance

variable {r c}

omit [DecidableEq ι] in
theorem contents_nodup (c : ι → ℤ) : (contents c).Nodup := Finset.sort_nodup _ _

omit [DecidableEq ι] in
theorem contents_toFinset (c : ι → ℤ) : (contents c).toFinset = Finset.univ.image c :=
  Finset.sort_toFinset _ _

theorem labels_entries (P : Matrix ι ι ℤ) :
    labels (entries r c P) =
      (contents c).map fun k ↦ (k, (Finset.univ.filter fun s ↦ c s = k).card) := by
  simp [labels, entries, Function.comp_def]

theorem map_content_finalValues (P : Matrix ι ι ℤ) :
    (finalValues (entries r c P)).map Entry.content = contents c := by
  have := congrArg (List.map Prod.fst) ((labels_finalValues (entries r c P)).trans (labels_entries P))
  simpa [labels, Function.comp_def] using this

theorem bound_eq_card {P : Matrix ι ι ℤ} {e : Entry} (he : e ∈ finalValues (entries r c P)) :
    e.bound = (Finset.univ.filter fun s ↦ c s = e.content).card := by
  have : (e.content, e.bound) ∈ labels (finalValues (entries r c P)) := List.mem_map_of_mem he
  rw [labels_finalValues, labels_entries] at this
  obtain ⟨k, -, hk⟩ := List.mem_map.mp this
  obtain ⟨rfl, h⟩ := Prod.mk.inj hk
  exact h.symm

theorem entry_unique {P : Matrix ι ι ℤ} {e f : Entry} (he : e ∈ finalValues (entries r c P))
    (hf : f ∈ finalValues (entries r c P)) (h : e.content = f.content) : e = f := by
  refine List.inj_on_of_nodup_map ?_ he hf h
  rw [map_content_finalValues]
  exact contents_nodup c

theorem exists_entry (P : Matrix ι ι ℤ) (s : ι) :
    ∃ e ∈ finalValues (entries r c P), e.content = c s := by
  have : c s ∈ (finalValues (entries r c P)).map Entry.content := by
    simp [map_content_finalValues, contents]
  simpa using this

theorem occupied_iff {d : List ℤ} {P : Matrix ι ι ℤ} {s : ι} {e : Entry}
    (he : e ∈ finalValues (entries r c P)) (hs : e.content = c s) :
    Occupied r c d P s ↔
      if 2 * e.value < e.bound ∨ (2 * e.value = e.bound ∧ FirstPositive (e.content :: d))
        then after r c s < e.value else before r c s < e.value := by
  constructor
  · rintro ⟨f, hf, hfs, h⟩
    rwa [entry_unique he hf (hs.trans hfs.symm)]
  · exact fun h ↦ ⟨e, he, hs, h⟩

theorem total_entries (hc : ∀ s t, r s = r t → c s = c t → s = t) (P : Matrix ι ι ℤ) :
    total (entries r c P) = trace P := by
  rw [← sum_blockTrace (r := r) (c := c) (fun s t hs ht ↦ hc s t (hs.trans ht.symm)) P, total,
    entries, List.map_map, ← List.sum_toFinset _ (contents_nodup c), contents_toFinset]
  rfl

theorem capacity_entries (P : Matrix ι ι ℤ) : capacity (entries r c P) = Fintype.card ι := by
  rw [capacity, entries, List.map_map, ← List.sum_toFinset _ (contents_nodup c), contents_toFinset]
  simp only [Function.comp_apply]
  rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise
    fun s _ ↦ Finset.mem_image_of_mem c (Finset.mem_univ s), Finset.card_univ]

theorem entry_mem_bounds (hc : ∀ s t, r s = r t → c s = c t → s = t) {P : Matrix ι ι ℤ}
    (h₀ : 0 ≤ trace P) (h₁ : trace P ≤ Fintype.card ι) {e : Entry}
    (he : e ∈ finalValues (entries r c P)) : 0 ≤ e.value ∧ e.value ≤ e.bound :=
  finalValues_mem_bounds (by rwa [total_entries hc]) (by rwa [total_entries hc, capacity_entries]) e he

/-- If the cells of a finite set have different places, then `z` of them have
fewer than `z` cells before them. -/
theorem card_filter_rank_lt {α : Type*} [DecidableEq α] (G : Finset α) (ρ : α → ℤ)
    (hρ : Set.InjOn ρ G) {z : ℕ} (hz : z ≤ G.card) :
    (G.filter fun s ↦ (G.filter fun t ↦ ρ t < ρ s).card < z).card = z := by
  let f : α → ℕ := fun s ↦ (G.filter fun t ↦ ρ t < ρ s).card
  have hlt : ∀ s ∈ G, ∀ t ∈ G, ρ s < ρ t → f s < f t := fun s hs t _ hst ↦
    Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun u hu ↦ by
      simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.trans hst⟩).mpr
        ⟨s, by simp [hs, hst], by simp⟩
  have hf : Set.InjOn f G := by
    intro s hs t ht h
    rcases lt_trichotomy (ρ s) (ρ t) with h' | h' | h'
    · exact absurd h (hlt s hs t ht h').ne
    · exact hρ hs ht h'
    · exact absurd h (hlt t ht s hs h').ne'
  have himage : G.image f = Finset.range G.card := by
    refine Finset.eq_of_subset_of_card_le (fun n hn ↦ ?_) ?_
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_range.mpr (Finset.card_lt_card
        (Finset.filter_ssubset.mpr ⟨s, hs, lt_irrefl _⟩))
    · rw [Finset.card_range, Finset.card_image_of_injOn hf]
  rw [← Finset.card_image_of_injOn (hf.mono (Finset.coe_subset.mpr (Finset.filter_subset _ G)))]
  have : (G.filter fun s ↦ f s < z).image f = Finset.range z := by
    ext n
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact hs.2
    · intro hn
      have : n ∈ G.image f := by rw [himage]; exact Finset.mem_range.mpr (by omega)
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp this
      exact ⟨s, ⟨hs, hn⟩, rfl⟩
  exact (congrArg Finset.card this).trans (Finset.card_range z)

/-- The final value is the number of occupied cells of the content. -/
theorem card_occupied_content (hc : ∀ s t, r s = r t → c s = c t → s = t) (d : List ℤ)
    {P : Matrix ι ι ℤ} (h₀ : 0 ≤ trace P) (h₁ : trace P ≤ Fintype.card ι) {e : Entry}
    (he : e ∈ finalValues (entries r c P)) :
    ((Finset.univ.filter fun s ↦ c s = e.content ∧ Occupied r c d P s).card : ℤ) = e.value := by
  obtain ⟨h0, h1⟩ := entry_mem_bounds hc h₀ h₁ he
  obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le h0
  let G := Finset.univ.filter fun s ↦ c s = e.content
  have hG : z ≤ G.card := by
    have := bound_eq_card he
    change e.bound = G.card at this
    omega
  have hinj : Set.InjOn (fun s ↦ (r s).tag) G := fun s hs t ht h ↦ by
    simp only [G, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs ht
    exact hc s t (Role.tag_injective h) (hs.trans ht.symm)
  have key : ∀ (ρ : ι → ℤ), Set.InjOn ρ G → ∀ N : ι → ℕ,
      (∀ s ∈ G, N s = (G.filter fun t ↦ ρ t < ρ s).card) →
      (G.filter fun s ↦ N s < z).card = z := fun ρ hρ N hN ↦ by
    rw [Finset.filter_congr fun s hs ↦ by rw [hN s hs]]
    exact card_filter_rank_lt G ρ hρ hG
  have hrank : ∀ s ∈ G, before r c s = (G.filter fun t ↦ ((r t).tag : ℤ) < (r s).tag).card ∧
      after r c s = (G.filter fun t ↦ -((r t).tag : ℤ) < -(r s).tag).card := by
    intro s hs
    have hs : c s = e.content := (Finset.mem_filter.mp hs).2
    simp only [before, after, G, Finset.filter_filter, hs, neg_lt_neg_iff, Nat.cast_lt, and_self]
  rw [hz, Nat.cast_inj, ← Finset.filter_filter]
  by_cases hl : 2 * e.value < e.bound ∨ (2 * e.value = e.bound ∧ FirstPositive (e.content :: d))
  · rw [Finset.filter_congr (q := fun s ↦ after r c s < z) fun s hs ↦ by
      rw [occupied_iff he (Finset.mem_filter.mp hs).2.symm, ite_eq_left hl, hz, Nat.cast_lt]]
    exact key (fun s ↦ -((r s).tag : ℤ)) (fun s hs t ht h ↦ hinj hs ht (by simpa using h)) _
      fun s hs ↦ (hrank s hs).2
  · rw [Finset.filter_congr (q := fun s ↦ before r c s < z) fun s hs ↦ by
      rw [occupied_iff he (Finset.mem_filter.mp hs).2.symm, ite_eq_right hl, hz, Nat.cast_lt]]
    exact key (fun s ↦ ((r s).tag : ℤ)) (fun s hs t ht h ↦ hinj hs ht (by simpa using h)) _
      fun s hs ↦ (hrank s hs).1

/-- The number of occupied cells is the trace of the matrix. -/
theorem card_occupied (hc : ∀ s t, r s = r t → c s = c t → s = t) (d : List ℤ)
    {P : Matrix ι ι ℤ} (h₀ : 0 ≤ trace P) (h₁ : trace P ≤ Fintype.card ι) :
    ((Finset.univ.filter (Occupied r c d P)).card : ℤ) = trace P := by
  rw [← total_entries hc P, ← total_finalValues, total,
    List.map_congr_left (g := (fun k ↦ ((Finset.univ.filter fun s ↦ c s = k ∧ Occupied r c d P s).card : ℤ)) ∘
      Entry.content) fun e he ↦ (card_occupied_content hc d h₀ h₁ he).symm,
    ← List.map_map, map_content_finalValues, ← List.sum_toFinset _ (contents_nodup c), contents_toFinset, ← Nat.cast_sum, Nat.cast_inj,
    Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ.image c)
      fun s _ ↦ Finset.mem_image_of_mem c (Finset.mem_univ s)]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg Finset.card ?_
  ext s
  simp [and_comm]

/-! ### Transposition -/

omit [DecidableEq ι] in
theorem contents_neg (c : ι → ℤ) :
    contents (fun s ↦ -c s) = ((contents c).map Neg.neg).reverse := by
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ h h' ↦ le_antisymm h h')
    (Finset.pairwise_sort _ _) ?_ ?_
  · rw [List.pairwise_reverse, List.pairwise_map]
    exact (Finset.pairwise_sort _ _).imp fun h ↦ neg_le_neg h
  · refine (List.perm_ext_iff_of_nodup (contents_nodup _) ?_).mpr fun k ↦ ?_
    · exact List.nodup_reverse.mpr ((contents_nodup c).map neg_injective)
    · simp [contents]

theorem entries_transpose (hc : ∀ s t, r s = r t → c s = c t → s = t)
    {P P' : Matrix ι ι ℤ} (h : P' * shift r c = shift r c * (1 - P)) :
    entries r (fun s ↦ -c s) P' = complement (entries r c P) := by
  rw [entries, contents_neg, complement, entries, List.map_reverse, List.map_map, List.map_map]
  refine congrArg List.reverse (List.map_congr_left fun k _ ↦ ?_)
  refine Entry.ext rfl ?_ ?_
  · simp [Entry.compl]
  · exact blockTrace_transpose (fun s t hs ht ↦ hc s t (hs.trans ht.symm)) h k

theorem firstPositive_neg {d : List ℤ} (hd : ∃ x ∈ d, x ≠ 0) :
    FirstPositive (d.map Neg.neg) ↔ ¬ FirstPositive d := by
  induction d with
  | nil => simp at hd
  | cons x d ih =>
    by_cases hx : x = 0
    · subst hx
      simpa [FirstPositive] using ih (by simpa using hd)
    · simp only [FirstPositive, List.map_cons, ne_eq, neg_eq_zero, hx, not_false_eq_true,
        decide_true, List.find?_cons_of_pos, Option.any_some, decide_eq_true_eq]
      omega

theorem not_firstPositive_of_zero {d : List ℤ} (hd : ∀ x ∈ d, x = 0) : ¬ FirstPositive d := by
  rw [FirstPositive, List.find?_eq_none.mpr fun x hx ↦ by simp [hd x hx]]
  simp

theorem before_add_after (hc : ∀ s t, r s = r t → c s = c t → s = t) (s : ι) :
    before r c s + after r c s + 1 = (Finset.univ.filter fun t ↦ c t = c s).card := by
  have h : (Finset.univ.filter fun t ↦ c t = c s) =
      insert s ((Finset.univ.filter fun t ↦ c t = c s ∧ (r t).tag < (r s).tag) ∪
        Finset.univ.filter fun t ↦ c t = c s ∧ (r s).tag < (r t).tag) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union]
    constructor
    · intro h
      rcases lt_trichotomy (r t).tag (r s).tag with h' | h' | h'
      · exact .inr (.inl ⟨h, h'⟩)
      · exact .inl (hc t s (Role.tag_injective h') h)
      · exact .inr (.inr ⟨h, h'⟩)
    · rintro (rfl | h | h)
      · rfl
      · exact h.1
      · exact h.1
  rw [h, Finset.card_insert_of_notMem (by simp), Finset.card_union_of_disjoint]
  · rfl
  · exact Finset.disjoint_filter.mpr fun t _ h h' ↦ lt_asymm h.2 h'.2

/-- A cell is occupied if and only if it is not occupied for the transposed triple, provided that the
content of the cell or some term of `d` is nonzero. -/
theorem occupied_transpose (hc : ∀ s t, r s = r t → c s = c t → s = t) {d : List ℤ}
    {P P' : Matrix ι ι ℤ} (h : P' * shift r c = shift r c * (1 - P)) {s : ι}
    (hs : ∃ x ∈ c s :: d, x ≠ 0) :
    Occupied r (fun s ↦ -c s) (d.map Neg.neg) P' s ↔ ¬ Occupied r c d P s := by
  obtain ⟨e, he, hes⟩ := exists_entry (r := r) P s
  have he' : e.compl ∈ finalValues (entries r (fun s ↦ -c s) P') := by
    rw [entries_transpose hc h, finalValues_complement, complement]
    simpa using ⟨e, he, rfl⟩
  have hb : before r (fun s ↦ -c s) s = before r c s := by simp [before]
  have ha : after r (fun s ↦ -c s) s = after r c s := by simp [after]
  have hn := before_add_after hc s
  rw [← hes, ← bound_eq_card he] at hn
  rw [occupied_iff he' (by simp [Entry.compl, hes]), occupied_iff he hes, hb, ha]
  have hpos : FirstPositive (e.compl.content :: d.map Neg.neg) ↔ ¬ FirstPositive (e.content :: d) := by
    simpa [Entry.compl] using firstPositive_neg (d := e.content :: d) (by rwa [hes])
  simp only [hpos]
  simp only [Entry.compl]
  by_cases hp : FirstPositive (e.content :: d) <;> simp only [hp, not_true_eq_false, not_false_eq_true,
    and_true, and_false, or_false] <;> split_ifs <;> omega

/-- If a matrix is its own transpose partner, then half of the cells of
content zero are occupied. -/
theorem two_mul_value_of_self_transpose (hc : ∀ s t, r s = r t → c s = c t → s = t)
    {P P' : Matrix ι ι ℤ} (h : P' * shift r c = shift r c * (1 - P)) {e f : Entry}
    (he : e ∈ finalValues (entries r c P)) (h0 : e.content = 0)
    (hf : f ∈ finalValues (entries r (fun s ↦ -c s) P')) (hf0 : f.content = 0)
    (hef : f.value = e.value) : 2 * e.value = e.bound := by
  have he' : e.compl ∈ finalValues (entries r (fun s ↦ -c s) P') := by
    rw [entries_transpose hc h, finalValues_complement, complement]
    simpa using ⟨e, he, rfl⟩
  have := entry_unique hf he' (by simp [Entry.compl, h0, hf0])
  rw [this] at hef
  simp only [Entry.compl] at hef
  omega

end QtSelection.ContentRule
