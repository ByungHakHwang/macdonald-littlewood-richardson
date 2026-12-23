import QtSelection.Geometry.Polygraph.ArrangementPointScheme
import QtSelection.Geometry.Polygraph.RankTwoArrangementComponents

/-!
# Haiman's cyclic shift identities on arranged polygraph points

Here the original label `0` and the omitted additional label `t` are zero-indexed.
The point predicate uses the assignments defining the actual arrangements.
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open RankTwo (labelPrefix mem_labelPrefix)

variable {L : Type*} [Zero L]

/-- A field-valued point of `Y(m,r,k)` in the ordered coordinate lists. -/
abbrev IsPrefixArrangementPoint {n l : ℕ} (p : Fin n → L × L) (q : Fin l → L × L)
    (m r k : ℕ) : Prop :=
  IsArrangementPoint p q m (labelPrefix n r) (labelPrefix l k)

private theorem isPrefixArrangementPoint_iff_exists_card {n l : ℕ}
    (p : Fin n → L × L) (q : Fin l → L × L) (m r k : ℕ) :
    IsPrefixArrangementPoint p q m r k ↔ ∃ f : Fin l → Fin n, AssignmentMatches p q f ∧
      m ≤ (horizontalZeroLabels p (labelPrefix n r) \ (labelPrefix l k).image f).card := by
  constructor
  · rintro ⟨s, hf, hz⟩
    have hs : s.val.2 ⊆ horizontalZeroLabels p (labelPrefix n r) \ (labelPrefix l k).image s.val.1 := by
      intro i hi
      exact Finset.mem_sdiff.mpr
        ⟨(mem_horizontalZeroLabels p _ i).mpr ⟨s.property.1 hi, hz i hi⟩,
          Finset.disjoint_left.mp s.property.2.1 hi⟩
    exact ⟨s.val.1, hf, s.property.2.2.trans (Finset.card_le_card hs)⟩
  · rintro ⟨f, hf, hm⟩
    exact isArrangementPoint_of_le_card_unused p q hf m (labelPrefix n r) (labelPrefix l k) hm

private theorem zero_mem_unused_iff {n l : ℕ} (p : Fin (n + 1) → L × L)
    (f : Fin l → Fin (n + 1)) (k : ℕ) :
    1 ≤ (horizontalZeroLabels p (labelPrefix (n + 1) 1) \ (labelPrefix l k).image f).card ↔
      (p 0).1 = 0 ∧ (0 : Fin (n + 1)) ∉ (labelPrefix l k).image f := by
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩
    have h := Finset.mem_sdiff.mp hi
    obtain ⟨hi, hz⟩ := (mem_horizontalZeroLabels p _ i).mp h.1
    have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp ((mem_labelPrefix 1 i).mp hi))
    simpa only [hi0] using And.intro hz h.2
  · rintro ⟨hz, h⟩
    exact ⟨0, Finset.mem_sdiff.mpr
      ⟨(mem_horizontalZeroLabels p _ 0).mpr ⟨by simp, hz⟩, h⟩⟩

private theorem labelPrefix_initial {n : ℕ} (k : ℕ) :
    ∀ ⦃i j : Fin n⦄, i ≤ j → j ∈ labelPrefix n k → i ∈ labelPrefix n k := by
  intro i j hij hj
  exact (mem_labelPrefix k i).mpr (lt_of_le_of_lt hij ((mem_labelPrefix k j).mp hj))

/-- Between the consecutive arrangements `Y(1,1,t-1)` and `Y(1,1,t)`,
original label zero is isolated and its first occurrence is the omitted label. -/
theorem prefixArrangement_boundary_firstOccurrence {n l : ℕ}
    (p : Fin (n + 1) → L × L) (q : Fin (l + 1) → L × L) (t : Fin (l + 1))
    (hBefore : IsPrefixArrangementPoint p q 1 1 t.val)
    (hAfter : ¬ IsPrefixArrangementPoint p q 1 1 (t.val + 1)) :
    (p 0).1 = 0 ∧ q t = p 0 ∧ (∀ i, p i = p 0 → i = 0) ∧
      ∀ j : Fin (l + 1), j < t → q j ≠ p 0 := by
  obtain ⟨f, hf, _⟩ := (isPrefixArrangementPoint_iff_exists_card p q 1 1 t.val).mp hBefore
  let fmax := maximumMatchingAssignment p q hf
  have hmax : AssignmentMatches p q fmax := maximumMatchingAssignment_matches p q hf
  have hcard : 1 ≤ (horizontalZeroLabels p (labelPrefix (n + 1) 1) \
      (labelPrefix (l + 1) t.val).image fmax).card :=
    (isArrangementPoint_iff_maximum p q hf 1 (labelPrefix (n + 1) 1)
      (labelPrefix (l + 1) t.val) (labelPrefix_initial 1)).mp hBefore
  obtain ⟨hz, hnot⟩ := (zero_mem_unused_iff p fmax t.val).mp hcard
  have ht : fmax t = 0 := by
    by_contra ht
    apply hAfter
    have hn : (0 : Fin (n + 1)) ∉ (labelPrefix (l + 1) (t.val + 1)).image fmax := by
      intro hi
      obtain ⟨j, hj, hfj⟩ := Finset.mem_image.mp hi
      have hle : j.val ≤ t.val := Nat.le_of_lt_succ ((mem_labelPrefix _ j).mp hj)
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hnot (Finset.mem_image.mpr ⟨j, (mem_labelPrefix _ j).mpr hlt, hfj⟩)
      · exact ht ((Fin.ext heq : j = t) ▸ hfj)
    exact (isPrefixArrangementPoint_iff_exists_card p q 1 1 (t.val + 1)).mpr
      ⟨fmax, hmax, (zero_mem_unused_iff p fmax (t.val + 1)).mpr ⟨hz, hn⟩⟩
  have hqt : q t = p 0 := (hmax t).symm.trans (congrArg p ht)
  have hiso (i : Fin (n + 1)) (hi : p i = p 0) : i = 0 := by
    have hle := le_maximumMatchingAssignment p q hf (hi.trans hqt.symm)
    change i ≤ fmax t at hle
    exact le_antisymm (ht ▸ hle) (Fin.zero_le i)
  refine ⟨hz, hqt, hiso, ?_⟩
  intro j hj heq
  exact hnot (Finset.mem_image.mpr ⟨j, (mem_labelPrefix _ j).mpr hj,
    hiso (fmax j) ((hmax j).trans heq)⟩)

/-- The first `k` labels, after deleting `t`, have this length. -/
def deletedPrefixLength {l : ℕ} (t : Fin (l + 1)) (k : ℕ) : ℕ :=
  if t.val < k then k - 1 else k

/-- Deletion uses the ordered inclusion of all labels except `t`. -/
theorem mem_labelPrefix_deleted_iff {l : ℕ} (t : Fin (l + 1)) (k : ℕ) (j : Fin l) :
    j ∈ labelPrefix l (deletedPrefixLength t k) ↔ t.succAbove j ∈ labelPrefix (l + 1) k := by
  rw [mem_labelPrefix, mem_labelPrefix]
  by_cases hj : j.val < t.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ (show j.castSucc < t from hj)]
    change j.val < deletedPrefixLength t k ↔ j.val < k
    unfold deletedPrefixLength
    split_ifs <;> omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (show t ≤ j.castSucc from Nat.le_of_not_gt hj)]
    change j.val < deletedPrefixLength t k ↔ j.val + 1 < k
    unfold deletedPrefixLength
    split_ifs <;> omega

/-- The cyclic rotation of the first `r-1` labels consists of the first `r`
labels with zero removed. -/
theorem mem_labelPrefix_finRotate_iff {n r : ℕ} (hr : r ≤ n + 1) (i : Fin (n + 1)) :
    i ∈ labelPrefix (n + 1) (r - 1) ↔
      finRotate (n + 1) i ∈ labelPrefix (n + 1) r ∧ finRotate (n + 1) i ≠ 0 := by
  rw [mem_labelPrefix, mem_labelPrefix]
  by_cases hi : i = Fin.last n
  · rw [hi, finRotate_last, Fin.val_last]
    simp
    omega
  · have hval := coe_finRotate_of_ne_last hi
    have hnz : finRotate (n + 1) i ≠ 0 := by
      intro h
      rw [h, Fin.val_zero] at hval
      omega
    rw [hval, and_iff_left hnz]
    omega

private theorem mem_image_deleted_iff {n l : ℕ} (f : Fin (l + 1) → Fin (n + 1))
    (t : Fin (l + 1)) (k : ℕ) (hft : f t = 0) (i : Fin (n + 1)) (hi : finRotate (n + 1) i ≠ 0) :
    i ∈ (labelPrefix l (deletedPrefixLength t k)).image (fun j ↦ (finRotate (n + 1)).symm (f (t.succAbove j))) ↔
      finRotate (n + 1) i ∈ (labelPrefix (l + 1) k).image f := by
  constructor
  · intro h
    obtain ⟨j, hj, hjf⟩ := Finset.mem_image.mp h
    refine Finset.mem_image.mpr ⟨t.succAbove j, (mem_labelPrefix_deleted_iff t k j).mp hj, ?_⟩
    simpa only [Equiv.apply_symm_apply] using congrArg (finRotate (n + 1)) hjf
  · intro h
    obtain ⟨j, hj, hjf⟩ := Finset.mem_image.mp h
    have hne : j ≠ t := by
      intro h
      exact hi (hjf.symm.trans (h ▸ hft))
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hne
    exact Finset.mem_image.mpr ⟨j', (mem_labelPrefix_deleted_iff t k j').mpr hj,
      (Equiv.symm_apply_eq (e := finRotate (n + 1))).mpr hjf⟩

private theorem map_unusedLabels_deleted {n l : ℕ} (p : Fin (n + 1) → L × L)
    (f : Fin (l + 1) → Fin (n + 1)) (t : Fin (l + 1)) (r k : ℕ)
    (hr : r ≤ n + 1) (hft : f t = 0) :
    ((horizontalZeroLabels (p ∘ finRotate (n + 1)) (labelPrefix (n + 1) (r - 1)) \
      (labelPrefix l (deletedPrefixLength t k)).image
        (fun j ↦ (finRotate (n + 1)).symm (f (t.succAbove j)))).map (finRotate (n + 1)).toEmbedding) =
      (horizontalZeroLabels p (labelPrefix (n + 1) r) \ (labelPrefix (l + 1) k).image f).erase 0 := by
  ext i
  obtain ⟨i, rfl⟩ := (finRotate (n + 1)).surjective i
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_sdiff,
    mem_horizontalZeroLabels, mem_horizontalZeroLabels, mem_labelPrefix_finRotate_iff hr]
  constructor
  · rintro ⟨⟨⟨hprefix, hne⟩, hz⟩, hn⟩
    exact ⟨hne, ⟨hprefix, hz⟩, fun hm ↦ hn ((mem_image_deleted_iff f t k hft i hne).mpr hm)⟩
  · rintro ⟨hne, ⟨hprefix, hz⟩, hn⟩
    exact ⟨⟨⟨hprefix, hne⟩, hz⟩, fun hm ↦ hn ((mem_image_deleted_iff f t k hft i hne).mp hm)⟩

private theorem unusedCount_iff_deleted {n l : ℕ} (p : Fin (n + 1) → L × L)
    (q : Fin (l + 1) → L × L) (f : Fin (l + 1) → Fin (n + 1))
    (t : Fin (l + 1)) (m r k : ℕ) (hr : 0 < r) (hrn : r ≤ n + 1)
    (hf : AssignmentMatches p q f) (hft : f t = 0) (hz : (p 0).1 = 0)
    (hFirst : ∀ j : Fin (l + 1), j < t → q j ≠ p 0) :
    m ≤ (horizontalZeroLabels p (labelPrefix (n + 1) r) \ (labelPrefix (l + 1) k).image f).card ↔
      (if t.val < k then m else m - 1) ≤
        (horizontalZeroLabels (p ∘ finRotate (n + 1)) (labelPrefix (n + 1) (r - 1)) \
          (labelPrefix l (deletedPrefixLength t k)).image
            (fun j ↦ (finRotate (n + 1)).symm (f (t.succAbove j)))).card := by
  let U := horizontalZeroLabels p (labelPrefix (n + 1) r) \ (labelPrefix (l + 1) k).image f
  have hc := congrArg Finset.card (map_unusedLabels_deleted p f t r k hrn hft)
  rw [Finset.card_map] at hc
  rw [hc]
  change m ≤ U.card ↔ (if t.val < k then m else m - 1) ≤ (U.erase 0).card
  by_cases hk : t.val < k
  · have hzero : (0 : Fin (n + 1)) ∉ U := by
      intro h
      exact (Finset.mem_sdiff.mp h).2 (Finset.mem_image.mpr ⟨t, (mem_labelPrefix k t).mpr hk, hft⟩)
    simp only [ite_eq_left hk, Finset.erase_eq_of_notMem hzero]
  · have hzero : (0 : Fin (n + 1)) ∈ U := by
      refine Finset.mem_sdiff.mpr ⟨(mem_horizontalZeroLabels p _ 0).mpr ⟨?_, hz⟩, ?_⟩
      · exact (mem_labelPrefix r 0).mpr hr
      · intro h
        obtain ⟨j, hj, hjf⟩ := Finset.mem_image.mp h
        have hjt : j < t := show j.val < t.val from
          Nat.lt_of_lt_of_le ((mem_labelPrefix k j).mp hj) (Nat.le_of_not_gt hk)
        exact hFirst j hjt ((hf j).symm.trans (congrArg p hjf))
    have hcard := Finset.card_erase_add_one hzero
    simp only [ite_eq_right hk]
    omega

/-- On the difference of the two consecutive first-coordinate arrangements,
delete the first occurrence of `p 0` and cyclically shift the original points.
If `k` precedes the deletion then the number of required zeros decreases by one. -/
theorem prefixArrangement_cyclicShift_on_boundary {n l : ℕ}
    (p : Fin (n + 1) → L × L) (q : Fin (l + 1) → L × L) (t : Fin (l + 1))
    (m r k : ℕ) (hr : 0 < r) (hrn : r ≤ n + 1)
    (hBefore : IsPrefixArrangementPoint p q 1 1 t.val)
    (hAfter : ¬ IsPrefixArrangementPoint p q 1 1 (t.val + 1)) :
    IsPrefixArrangementPoint p q m r k ↔
      IsPrefixArrangementPoint (p ∘ finRotate (n + 1)) (q ∘ t.succAbove)
        (if t.val < k then m else m - 1) (r - 1) (deletedPrefixLength t k) := by
  obtain ⟨hz, hqt, hiso, hFirst⟩ := prefixArrangement_boundary_firstOccurrence p q t hBefore hAfter
  rw [isPrefixArrangementPoint_iff_exists_card, isPrefixArrangementPoint_iff_exists_card]
  constructor
  · rintro ⟨f, hf, hCount⟩
    let g (j : Fin l) := (finRotate (n + 1)).symm (f (t.succAbove j))
    have hft : f t = 0 := hiso _ ((hf t).trans hqt)
    refine ⟨g, ?_, (unusedCount_iff_deleted p q f t m r k hr hrn hf hft hz hFirst).mp hCount⟩
    intro j
    simpa only [Function.comp_apply, g, Equiv.apply_symm_apply] using hf (t.succAbove j)
  · rintro ⟨g, hg, hCount⟩
    let f : Fin (l + 1) → Fin (n + 1) :=
      Fin.insertNth (α := fun _ ↦ Fin (n + 1)) t 0 (fun j ↦ finRotate (n + 1) (g j))
    have hft : f t = 0 := Fin.insertNth_apply_same _ _ _
    have hf : AssignmentMatches p q f := by
      intro j
      by_cases hj : j = t
      · subst j
        exact (congrArg p hft).trans hqt.symm
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
        simpa only [f, Fin.insertNth_apply_succAbove, Function.comp_apply] using hg j'
    refine ⟨f, hf, (unusedCount_iff_deleted p q f t m r k hr hrn hf hft hz hFirst).mpr ?_⟩
    simpa only [f, Fin.insertNth_apply_succAbove, Equiv.symm_apply_apply] using hCount

private theorem prefixArrangement_union_inter_cyclicShift {n l : ℕ}
    (p : Fin (n + 1) → L × L) (q : Fin (l + 1) → L × L) (t : Fin (l + 1))
    (m r k : ℕ) (hr : 0 < r) (hrn : r ≤ n + 1) :
    IsPrefixArrangementPoint p q 1 1 (t.val + 1) ∨
        (IsPrefixArrangementPoint p q m r k ∧ IsPrefixArrangementPoint p q 1 1 t.val) ↔
      IsPrefixArrangementPoint p q 1 1 (t.val + 1) ∨
        (IsPrefixArrangementPoint (p ∘ finRotate (n + 1)) (q ∘ t.succAbove)
          (if t.val < k then m else m - 1) (r - 1) (deletedPrefixLength t k) ∧
          IsPrefixArrangementPoint p q 1 1 t.val) := by
  by_cases hAfter : IsPrefixArrangementPoint p q 1 1 (t.val + 1)
  · simp only [hAfter, true_or]
  · by_cases hBefore : IsPrefixArrangementPoint p q 1 1 t.val
    · simpa only [hAfter, hBefore, false_or, and_true] using
        prefixArrangement_cyclicShift_on_boundary p q t m r k hr hrn hBefore hAfter
    · simp only [hAfter, hBefore, and_false, or_false]

/-- Haiman (107), when the prefix of length `k` ends before the deleted label. -/
theorem prefixArrangement_union_inter_cyclicShift_before {n l : ℕ}
    (p : Fin (n + 1) → L × L) (q : Fin (l + 1) → L × L) (t : Fin (l + 1))
    (m r k : ℕ) (hr : 0 < r) (hrn : r ≤ n + 1) (hk : k ≤ t.val) :
    IsPrefixArrangementPoint p q 1 1 (t.val + 1) ∨
        (IsPrefixArrangementPoint p q m r k ∧ IsPrefixArrangementPoint p q 1 1 t.val) ↔
      IsPrefixArrangementPoint p q 1 1 (t.val + 1) ∨
        (IsPrefixArrangementPoint (p ∘ finRotate (n + 1)) (q ∘ t.succAbove) (m - 1) (r - 1) k ∧
          IsPrefixArrangementPoint p q 1 1 t.val) := by
  simpa only [deletedPrefixLength, ite_eq_right (Nat.not_lt_of_ge hk)] using
    prefixArrangement_union_inter_cyclicShift p q t m r k hr hrn

/-- Haiman (108), when the prefix of length `k` includes the deleted label. -/
theorem prefixArrangement_union_inter_cyclicShift_after {n l : ℕ}
    (p : Fin (n + 1) → L × L) (q : Fin (l + 1) → L × L) (t : Fin (l + 1))
    (m r k : ℕ) (hr : 0 < r) (hrn : r ≤ n + 1) (hk : t.val < k) :
    IsPrefixArrangementPoint p q 1 1 (t.val + 1) ∨
        (IsPrefixArrangementPoint p q m r k ∧ IsPrefixArrangementPoint p q 1 1 t.val) ↔
      IsPrefixArrangementPoint p q 1 1 (t.val + 1) ∨
        (IsPrefixArrangementPoint (p ∘ finRotate (n + 1)) (q ∘ t.succAbove) m (r - 1) (k - 1) ∧
          IsPrefixArrangementPoint p q 1 1 t.val) := by
  simpa only [deletedPrefixLength, ite_eq_left hk] using
    prefixArrangement_union_inter_cyclicShift p q t m r k hr hrn

/-- The coordinate-label map for deleting one added label and cyclically
shifting the original labels. -/
def cyclicDeleteVariables {n l : ℕ} (t : Fin (l + 1)) :
    (Fin (n + 1) × Bool) ⊕ (Fin l × Bool) → (Fin (n + 1) × Bool) ⊕ (Fin (l + 1) × Bool)
  | .inl (i, b) => .inl (finRotate (n + 1) i, b)
  | .inr (j, b) => .inr (t.succAbove j, b)

/-- Delete one additional coordinate pair and cyclically shift the original points. -/
def cyclicDeleteCoordinates {n l : ℕ} (t : Fin (l + 1))
    (c : (Fin (n + 1) × Bool) ⊕ (Fin (l + 1) × Bool) → L) : (Fin (n + 1) × Bool) ⊕ (Fin l × Bool) → L :=
  c ∘ cyclicDeleteVariables t

omit [Zero L] in
@[simp]
theorem cyclicDeleteCoordinates_pointCoordinates {n l : ℕ}
    (p : Fin (n + 1) → L × L) (q : Fin (l + 1) → L × L) (t : Fin (l + 1)) :
    cyclicDeleteCoordinates t (pointCoordinates p q) =
      pointCoordinates (p ∘ finRotate (n + 1)) (q ∘ t.succAbove) := by
  funext v
  rcases v with ⟨i, b⟩ | ⟨j, b⟩ <;> cases b <;> rfl

section CoordinatePullback

open MvPolynomial

variable (S : Type*) [CommRing S] {n l : ℕ} (t : Fin (l + 1))

local notation "C₁" => CoordinateRing S (Fin (n + 1)) (Fin l)
local notation "C₂" => CoordinateRing S (Fin (n + 1)) (Fin (l + 1))
local notation "P₁" => AmbientRing S (Fin (n + 1)) (Fin l)
local notation "P₂" => AmbientRing S (Fin (n + 1)) (Fin (l + 1))
local notation "ρ" => (rename (R := S) (cyclicDeleteVariables (n := n) t) : P₁ →ₐ[S] P₂)

private theorem cyclicDeleteRename_mem_relations {p : P₁}
    (hp : p ∈ relations S (Fin (n + 1)) (Fin l)) :
    ρ p ∈ relations S (Fin (n + 1)) (Fin (l + 1)) := by
  apply Ideal.mem_iInf.mpr
  intro f
  let g (j : Fin l) := (finRotate (n + 1)).symm (f (t.succAbove j))
  let r : OrderedRing S (Fin (n + 1)) →ₐ[S] OrderedRing S (Fin (n + 1)) :=
    rename fun v ↦ (finRotate (n + 1) v.1, v.2)
  have hComp : (sectionEval S (Fin (n + 1)) (Fin (l + 1)) f).comp (ρ) =
      r.comp (sectionEval S (Fin (n + 1)) (Fin l) g) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i, b⟩ | ⟨j, b⟩)
    · simp only [AlgHom.comp_apply, rename_X, cyclicDeleteVariables, sectionEval_original, r]
    · simp only [AlgHom.comp_apply, rename_X, cyclicDeleteVariables, sectionEval_additional,
        Equiv.apply_symm_apply, r, g]
  have hg : sectionEval S (Fin (n + 1)) (Fin l) g p = 0 := (Ideal.mem_iInf.mp hp) g
  change (sectionEval S (Fin (n + 1)) (Fin (l + 1)) f) ((ρ) p) = 0
  rw [← AlgHom.comp_apply, hComp, AlgHom.comp_apply, hg, map_zero]

/-- The opposite coordinate map of the actual polygraph projection and cyclic
shift. Its domain has one fewer additional label. -/
def cyclicDeleteAlgHom : C₁ →ₐ[S] C₂ :=
  Ideal.Quotient.liftₐ (relations S (Fin (n + 1)) (Fin l))
    ((Ideal.Quotient.mkₐ S (relations S (Fin (n + 1)) (Fin (l + 1)))).comp (ρ))
    (fun _ hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (cyclicDeleteRename_mem_relations S t hp))

@[simp]
theorem cyclicDeleteAlgHom_mk (p : P₁) :
    cyclicDeleteAlgHom S t (Ideal.Quotient.mk (relations S (Fin (n + 1)) (Fin l)) p) =
      Ideal.Quotient.mk (relations S (Fin (n + 1)) (Fin (l + 1))) ((ρ) p) := rfl

end CoordinatePullback

section FieldLoci

variable (k K : Type*) [Field k] [Field K] [Algebra k K]

private abbrev polygraphZeroLocus {n l : ℕ} (I : Ideal (CoordinateRing k (Fin n) (Fin l))) :
    Set ((Fin n × Bool) ⊕ (Fin l × Bool) → K) :=
  MvPolynomial.zeroLocus K (I.comap (Ideal.Quotient.mk (relations k (Fin n) (Fin l))))

/-- The ordered field-valued zero locus of the actual prefix arrangement ideal. -/
abbrev prefixArrangementZeroLocus (n l m r j : ℕ) : Set ((Fin n × Bool) ⊕ (Fin l × Bool) → K) :=
  polygraphZeroLocus k K (RankTwo.prefixArrangementIdeal k n l m r j)

@[simp]
theorem pointCoordinates_mem_prefixArrangementZeroLocus {n l : ℕ}
    (p : Fin n → K × K) (q : Fin l → K × K) (m r j : ℕ) :
    pointCoordinates p q ∈ prefixArrangementZeroLocus k K n l m r j ↔ IsPrefixArrangementPoint p q m r j :=
  mem_zeroLocus_arrangement_iff p q m (labelPrefix n r) (labelPrefix l j)

/-- The field-valued zero-locus identity (107) for the actual prefix ideals. -/
theorem zeroLocus_prefixArrangement_cyclicShift_before {n l : ℕ}
    (t : Fin (l + 1)) (m r j : ℕ) (hr : 0 < r) (hrn : r ≤ n + 1) (hj : j ≤ t.val) :
    prefixArrangementZeroLocus k K (n + 1) (l + 1) 1 1 (t.val + 1) ∪
        (prefixArrangementZeroLocus k K (n + 1) (l + 1) m r j ∩
          prefixArrangementZeroLocus k K (n + 1) (l + 1) 1 1 t.val) =
      prefixArrangementZeroLocus k K (n + 1) (l + 1) 1 1 (t.val + 1) ∪
        ((cyclicDeleteCoordinates t) ⁻¹' prefixArrangementZeroLocus k K (n + 1) l (m - 1) (r - 1) j ∩
          prefixArrangementZeroLocus k K (n + 1) (l + 1) 1 1 t.val) := by
  ext c
  let p (i : Fin (n + 1)) := (c (.inl (i, false)), c (.inl (i, true)))
  let q (j : Fin (l + 1)) := (c (.inr (j, false)), c (.inr (j, true)))
  have hc : pointCoordinates p q = c := pointCoordinates_reconstruct c
  rw [← hc]
  simpa only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
    cyclicDeleteCoordinates_pointCoordinates, pointCoordinates_mem_prefixArrangementZeroLocus] using
    prefixArrangement_union_inter_cyclicShift_before p q t m r j hr hrn hj

/-- The field-valued zero-locus identity (108) for the actual prefix ideals. -/
theorem zeroLocus_prefixArrangement_cyclicShift_after {n l : ℕ}
    (t : Fin (l + 1)) (m r j : ℕ) (hr : 0 < r) (hrn : r ≤ n + 1) (hj : t.val < j) :
    prefixArrangementZeroLocus k K (n + 1) (l + 1) 1 1 (t.val + 1) ∪
        (prefixArrangementZeroLocus k K (n + 1) (l + 1) m r j ∩
          prefixArrangementZeroLocus k K (n + 1) (l + 1) 1 1 t.val) =
      prefixArrangementZeroLocus k K (n + 1) (l + 1) 1 1 (t.val + 1) ∪
        ((cyclicDeleteCoordinates t) ⁻¹' prefixArrangementZeroLocus k K (n + 1) l m (r - 1) (j - 1) ∩
          prefixArrangementZeroLocus k K (n + 1) (l + 1) 1 1 t.val) := by
  ext c
  let p (i : Fin (n + 1)) := (c (.inl (i, false)), c (.inl (i, true)))
  let q (j : Fin (l + 1)) := (c (.inr (j, false)), c (.inr (j, true)))
  have hc : pointCoordinates p q = c := pointCoordinates_reconstruct c
  rw [← hc]
  simpa only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
    cyclicDeleteCoordinates_pointCoordinates, pointCoordinates_mem_prefixArrangementZeroLocus] using
    prefixArrangement_union_inter_cyclicShift_after p q t m r j hr hrn hj

private theorem polygraphZeroLocus_inf {n l : ℕ} (I J : Ideal (CoordinateRing k (Fin n) (Fin l))) :
    polygraphZeroLocus k K (I ⊓ J) = polygraphZeroLocus k K I ∪ polygraphZeroLocus k K J := by
  ext x
  let q := Ideal.Quotient.mk (relations k (Fin n) (Fin l))
  let P := RingHom.ker (MvPolynomial.aeval (R := k) x).toRingHom
  change ((I ⊓ J).comap q ≤ P) ↔ I.comap q ≤ P ∨ J.comap q ≤ P
  rw [Ideal.comap_inf]
  exact (RingHom.ker_isPrime (MvPolynomial.aeval (R := k) x).toRingHom).inf_le

private theorem polygraphZeroLocus_sup {n l : ℕ} (I J : Ideal (CoordinateRing k (Fin n) (Fin l))) :
    polygraphZeroLocus k K (I ⊔ J) = polygraphZeroLocus k K I ∩ polygraphZeroLocus k K J := by
  ext x
  let q := Ideal.Quotient.mk (relations k (Fin n) (Fin l))
  let P := RingHom.ker (MvPolynomial.aeval (R := k) x).toRingHom
  change ((I ⊔ J).comap q ≤ P) ↔ I.comap q ≤ P ∧ J.comap q ≤ P
  have hs : Function.Surjective q := Ideal.Quotient.mk_surjective
  rw [← Ideal.map_sup_comap_of_surjective q hs I J, Ideal.comap_map_of_surjective q hs,
    sup_eq_left.mpr (show Ideal.comap q ⊥ ≤ I.comap q ⊔ J.comap q from
      (Ideal.comap_mono bot_le).trans le_sup_left)]
  exact sup_le_iff

private theorem polygraphZeroLocus_subset_relations {n l : ℕ} (I : Ideal (CoordinateRing k (Fin n) (Fin l))) :
    polygraphZeroLocus k K I ⊆ MvPolynomial.zeroLocus K (relations k (Fin n) (Fin l)) := by
  let q := Ideal.Quotient.mk (relations k (Fin n) (Fin l))
  apply MvPolynomial.zeroLocus_anti_mono
  change relations k (Fin n) (Fin l) ≤ I.comap q
  have hq : RingHom.ker q = relations k (Fin n) (Fin l) := Ideal.mk_ker
  exact hq.symm.le.trans (Ideal.ker_le_comap q)

private theorem polygraphZeroLocus_map_cyclicDelete {n l : ℕ} (t : Fin (l + 1))
    (I : Ideal (CoordinateRing k (Fin (n + 1)) (Fin l))) :
    polygraphZeroLocus k K (I.map (cyclicDeleteAlgHom k t).toRingHom) =
      (cyclicDeleteCoordinates t) ⁻¹' polygraphZeroLocus k K I ∩
        MvPolynomial.zeroLocus K (relations k (Fin (n + 1)) (Fin (l + 1))) := by
  let qSmall := Ideal.Quotient.mk (relations k (Fin (n + 1)) (Fin l))
  let qBig := Ideal.Quotient.mk (relations k (Fin (n + 1)) (Fin (l + 1)))
  let z := (MvPolynomial.rename (R := k) (cyclicDeleteVariables (n := n) t)).toRingHom
  let a := (cyclicDeleteAlgHom (n := n) k t).toRingHom
  have hComp : a.comp qSmall = qBig.comp z := rfl
  have hImg : ((I.comap qSmall).map z).map qBig = I.map a := by
    rw [Ideal.map_map, ← hComp, ← Ideal.map_map,
      Ideal.map_comap_of_surjective qSmall Ideal.Quotient.mk_surjective]
  have hKer : Ideal.comap qBig ⊥ = relations k (Fin (n + 1)) (Fin (l + 1)) := Ideal.mk_ker
  have hPull : (I.map a).comap qBig = (I.comap qSmall).map z ⊔ relations k (Fin (n + 1)) (Fin (l + 1)) := by
    rw [← hImg, Ideal.comap_map_of_surjective qBig Ideal.Quotient.mk_surjective, hKer]
  ext c
  let e := (MvPolynomial.aeval (R := k) c).toRingHom
  let e' := (MvPolynomial.aeval (R := k) (cyclicDeleteCoordinates t c)).toRingHom
  change ((I.map a).comap qBig ≤ RingHom.ker e) ↔
    (I.comap qSmall ≤ RingHom.ker e') ∧ (relations k (Fin (n + 1)) (Fin (l + 1)) ≤ RingHom.ker e)
  have he : e.comp z = e' :=
    RingHom.ext fun p ↦ MvPolynomial.aeval_rename (R := k) (cyclicDeleteVariables t) c p
  rw [hPull, sup_le_iff, Ideal.map_le_iff_le_comap, RingHom.comap_ker, he]

private theorem radical_inf_sup_cyclicShift_of_loci [IsAlgClosed K] {n l : ℕ} (t : Fin (l + 1))
    (I J U : Ideal (CoordinateRing k (Fin (n + 1)) (Fin (l + 1))))
    (V : Ideal (CoordinateRing k (Fin (n + 1)) (Fin l)))
    (hl : polygraphZeroLocus k K I ∪ (polygraphZeroLocus k K J ∩ polygraphZeroLocus k K U) =
      polygraphZeroLocus k K I ∪
        ((cyclicDeleteCoordinates t) ⁻¹' polygraphZeroLocus k K V ∩ polygraphZeroLocus k K U)) :
    (I ⊓ (J ⊔ U)).radical = (I ⊓ (V.map (cyclicDeleteAlgHom k t).toRingHom ⊔ U)).radical := by
  let W := I ⊓ (J ⊔ U)
  let W' := I ⊓ (V.map (cyclicDeleteAlgHom k t).toRingHom ⊔ U)
  have hz : polygraphZeroLocus k K W = polygraphZeroLocus k K W' := by
    dsimp only [W, W']
    rw [polygraphZeroLocus_inf, polygraphZeroLocus_inf, polygraphZeroLocus_sup, polygraphZeroLocus_sup,
      polygraphZeroLocus_map_cyclicDelete, Set.inter_assoc,
      Set.inter_eq_right.mpr (polygraphZeroLocus_subset_relations k K U)]
    exact hl
  let q := Ideal.Quotient.mk (relations k (Fin (n + 1)) (Fin (l + 1)))
  apply Ideal.comap_injective_of_surjective q Ideal.Quotient.mk_surjective
  change W.radical.comap q = W'.radical.comap q
  calc
    _ = (W.comap q).radical := Ideal.comap_radical q W
    _ = MvPolynomial.vanishingIdeal k (polygraphZeroLocus k K W) :=
      (MvPolynomial.vanishingIdeal_zeroLocus_eq_radical _).symm
    _ = MvPolynomial.vanishingIdeal k (polygraphZeroLocus k K W') := congrArg (MvPolynomial.vanishingIdeal k) hz
    _ = (W'.comap q).radical := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical _
    _ = _ := (Ideal.comap_radical q W').symm

end FieldLoci

section Radical

variable (k : Type*) [Field k] {n l : ℕ}
variable (t : Fin (l + 1)) (m r j : ℕ)

local notation "I" => RankTwo.prefixArrangementIdeal k (n + 1) (l + 1)
local notation "I'" => RankTwo.prefixArrangementIdeal k (n + 1) l
local notation "φ" => AlgHom.toRingHom (cyclicDeleteAlgHom (n := n) k t)

/-- The radical-ideal form of Haiman (107) in the actual polygraph ring. -/
theorem radical_prefixArrangement_cyclicShift_before (hr : 0 < r) (hrn : r ≤ n + 1) (hj : j ≤ t.val) :
    (I 1 1 (t.val + 1) ⊓ (I m r j ⊔ I 1 1 t.val)).radical =
      (I 1 1 (t.val + 1) ⊓ ((I' (m - 1) (r - 1) j).map φ ⊔ I 1 1 t.val)).radical :=
  radical_inf_sup_cyclicShift_of_loci k (AlgebraicClosure k) t _ _ _ _
    (zeroLocus_prefixArrangement_cyclicShift_before k (AlgebraicClosure k) t m r j hr hrn hj)

/-- The radical-ideal form of Haiman (108) in the actual polygraph ring. -/
theorem radical_prefixArrangement_cyclicShift_after (hr : 0 < r) (hrn : r ≤ n + 1) (hj : t.val < j) :
    (I 1 1 (t.val + 1) ⊓ (I m r j ⊔ I 1 1 t.val)).radical =
      (I 1 1 (t.val + 1) ⊓ ((I' m (r - 1) (j - 1)).map φ ⊔ I 1 1 t.val)).radical :=
  radical_inf_sup_cyclicShift_of_loci k (AlgebraicClosure k) t _ _ _ _
    (zeroLocus_prefixArrangement_cyclicShift_after k (AlgebraicClosure k) t m r j hr hrn hj)

end Radical

end QtSelection.Geometry.Polygraph
