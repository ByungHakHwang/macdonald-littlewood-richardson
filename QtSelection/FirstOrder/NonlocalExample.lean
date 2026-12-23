import QtSelection.LR.Horn.RankOnePieri

/-!
# Exact first-order values in the nonlocality example

The input diagrams are `(3, 3, 2)` and `(3, 3, 3, 1)`. The two output diagrams
are `(5, 5, 3, 3, 2)` and `(5, 5, 4, 2, 2)`.

The input diagrams have no removable rim hook of length seven. Each output
has one removal, and the LR first-row bound limits additions back to the
original degree. A single different diagram contributes to the second
output. Its coefficient is checked using its unique LR tableau.
-/

noncomputable section

open QtSelection YoungDiagram TauCeti

namespace QtSelection.Examples

private theorem height_ofRows (w : List ℕ) (h : w.SortedGE) (hp : ∀ x ∈ w, 0 < x) :
    (YoungDiagram.ofRowLens w h).colLen 0 = w.length := by
  rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_ofRowLens_eq_self hp]

private def betaRows (w : List ℕ) (i : Fin w.length) : ℕ :=
  w[i]?.getD 0 + (w.length - 1 - i)

private def removedBeta {n : ℕ} (β : Fin n → ℕ) (r : ℕ)
    (a b i : Fin n) : ℕ :=
  if i < a ∨ b < i then β i
  else if i < b then β ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  else β a - r

private theorem rimHook_removedBeta {P Q : YoungDiagram} {n r : ℕ}
    (h : P.IsRimHook Q) (hGap : Q.card + r = P.card) (hP : P.colLen 0 ≤ n) :
    ∃ a b : Fin n, a ≤ b ∧ r ≤ P.betaNumber n a ∧
      (∀ i : Fin n, Q.betaNumber n i = removedBeta (fun j : Fin n ↦ P.betaNumber n j) r a b i) := by
  obtain ⟨a, b, hab', hab⟩ := h.exists_rimHookRows_eq_Icc
  have hbn := (h.lt_colLen_of_rimHookRows_eq_Icc hab).trans_le hP
  let a' : Fin n := ⟨a, hab'.trans_lt hbn⟩
  let b' : Fin n := ⟨b, hbn⟩
  have hmove := h.card_add_betaNumber hab hbn
  refine ⟨a', b', hab', by dsimp [a']; omega, ?_⟩
  intro i
  unfold removedBeta
  split_ifs with hout hmid
  · apply YoungDiagram.betaNumber_eq_of_notMem_rimHookRows h.le
    rw [hab, Finset.mem_Icc]
    rcases hout with hl | hr
    · exact fun hb ↦ (Nat.not_lt_of_ge hb.1) hl
    · exact fun hb ↦ (Nat.not_lt_of_ge hb.2) hr
  · have hai : a ≤ i := by exact Nat.le_of_not_gt (fun hi ↦ hout (Or.inl hi))
    have hib : (i : ℕ) < b := hmid
    have hsucc : ((i : ℕ) + 1) % n = (i : ℕ) + 1 := Nat.mod_eq_of_lt (by omega)
    change Q.betaNumber n i = P.betaNumber n ((i.val + 1) % n)
    rw [hsucc]
    exact h.betaNumber_eq_betaNumber_succ hab hai hib hbn
  · have hi : (i : ℕ) = b := by
      have hl : b ≤ i := Nat.le_of_not_gt hmid
      have hr : (i : ℕ) ≤ b := Nat.le_of_not_gt (fun ht ↦ hout (Or.inr ht))
      omega
    rw [hi]
    change Q.betaNumber n b = P.betaNumber n a - r
    omega

private theorem rimHook_removalCertificate
    {w : List ℕ} {hw : w.SortedGE} (hp : ∀ x ∈ w, 0 < x) (r : ℕ)
    {Q : YoungDiagram} (h : (YoungDiagram.ofRowLens w hw).IsRimHook Q)
    (hGap : Q.card + r = (YoungDiagram.ofRowLens w hw).card) :
    ∃ a b : Fin w.length, a ≤ b ∧ r ≤ betaRows w a ∧
      StrictAnti (removedBeta (betaRows w) r a b) ∧
      ∀ i : Fin w.length, Q.betaNumber w.length i = removedBeta (betaRows w) r a b i := by
  have hP := (height_ofRows w hw hp).le
  obtain ⟨a, b, hab, hpos, heq⟩ := rimHook_removedBeta h hGap hP
  have hβ : (fun i : Fin w.length ↦ (YoungDiagram.ofRowLens w hw).betaNumber w.length i) =
      betaRows w := by funext i; rw [YoungDiagram.betaNumber_def, rowLen_ofRows]; rfl
  have heq' (i : Fin w.length) : Q.betaNumber w.length i =
      removedBeta (betaRows w) r a b i := by simpa only [hβ] using heq i
  refine ⟨a, b, hab, hβ ▸ hpos, ?_, heq'⟩
  intro i j hij
  rw [← heq' i, ← heq' j]
  exact Q.betaNumber_lt_betaNumber hij j.isLt

private def D (w : List ℕ) (h : w.SortedGE) := YoungDiagram.ofRowLens w h
private def left := D [3, 3, 2] (by decide)
private def right := D [3, 3, 3, 1] (by decide)
private def outer := D [5, 5, 3, 3, 2] (by decide)
private def outerStar := D [5, 5, 4, 2, 2] (by decide)
private def lower := D [5, 2, 2, 1, 1] (by decide)
private def lowerStar := D [5, 3, 1, 1, 1] (by decide)
private def higherStar := D [6, 6, 4, 1, 1] (by decide)

private theorem noRemovalLeft {Q : YoungDiagram} (h : Q.card + 7 = left.card) :
    ¬ left.IsRimHook Q := by
  intro hr
  obtain ⟨a, b, hle, hpos, ha, -⟩ := rimHook_removalCertificate (hw := by decide) (by decide) 7 hr h
  have pass : ∀ (a b : Fin 3), a ≤ b → 7 ≤ betaRows [3,3,2] a →
      ¬ StrictAnti (removedBeta (betaRows [3,3,2]) 7 a b) := by decide +kernel
  exact pass a b hle hpos ha

private theorem noRemovalRight {Q : YoungDiagram} (h : Q.card + 7 = right.card) :
    ¬ right.IsRimHook Q := by
  intro hr
  obtain ⟨a, b, hle, hpos, ha, -⟩ := rimHook_removalCertificate (hw := by decide) (by decide) 7 hr h
  have pass : ∀ (a b : Fin 4), a ≤ b → 7 ≤ betaRows [3,3,3,1] a →
      ¬ StrictAnti (removedBeta (betaRows [3,3,3,1]) 7 a b) := by decide +kernel
  exact pass a b hle hpos ha

private theorem uniqueRemovalOuter {Q : YoungDiagram} (h : Q.card + 7 = outer.card)
    (hr : outer.IsRimHook Q) : Q = lower := by
  obtain ⟨a, b, hle, hpos, ha, heq⟩ := rimHook_removalCertificate (hw := by decide) (by decide) 7 hr h
  have pass : ∀ (a b : Fin 5), a ≤ b → 7 ≤ betaRows [5,5,3,3,2] a →
      StrictAnti (removedBeta (betaRows [5,5,3,3,2]) 7 a b) → a = 1 ∧ b = 4 := by decide +kernel
  obtain ⟨rfl, rfl⟩ := pass a b hle hpos ha
  have hQ : Q.colLen 0 ≤ 5 := (QtSelection.colLen_mono hr.le 0).trans_eq
    (height_ofRows [5,5,3,3,2] (by decide) (by decide))
  have hLower : lower.colLen 0 ≤ 5 := (height_ofRows [5,2,2,1,1] (by decide) (by decide)).le
  apply YoungDiagram.eq_of_betaNumber_eq hQ hLower
  intro i hi
  refine (heq ⟨i, hi⟩).trans ?_
  change _ = (YoungDiagram.ofRowLens [5,2,2,1,1] (by decide)).betaNumber 5 i
  rw [YoungDiagram.betaNumber_def, rowLen_ofRows]
  exact (show ∀ j : Fin 5, removedBeta (betaRows [5,5,3,3,2]) 7 1 4 j =
    betaRows [5,2,2,1,1] j by decide +kernel) ⟨i, hi⟩

private theorem uniqueRemovalOuterStar {Q : YoungDiagram} (h : Q.card + 7 = outerStar.card)
    (hr : outerStar.IsRimHook Q) : Q = lowerStar := by
  obtain ⟨a, b, hle, hpos, ha, heq⟩ := rimHook_removalCertificate (hw := by decide) (by decide) 7 hr h
  have pass : ∀ (a b : Fin 5), a ≤ b → 7 ≤ betaRows [5,5,4,2,2] a →
      StrictAnti (removedBeta (betaRows [5,5,4,2,2]) 7 a b) → a = 1 ∧ b = 4 := by decide +kernel
  obtain ⟨rfl, rfl⟩ := pass a b hle hpos ha
  have hQ : Q.colLen 0 ≤ 5 := (QtSelection.colLen_mono hr.le 0).trans_eq
    (height_ofRows [5,5,4,2,2] (by decide) (by decide))
  have hLower : lowerStar.colLen 0 ≤ 5 := (height_ofRows [5,3,1,1,1] (by decide) (by decide)).le
  apply YoungDiagram.eq_of_betaNumber_eq hQ hLower
  intro i hi
  refine (heq ⟨i, hi⟩).trans ?_
  change _ = (YoungDiagram.ofRowLens [5,3,1,1,1] (by decide)).betaNumber 5 i
  rw [YoungDiagram.betaNumber_def, rowLen_ofRows]
  exact (show ∀ j : Fin 5, removedBeta (betaRows [5,5,4,2,2]) 7 1 4 j =
    betaRows [5,3,1,1,1] j by decide +kernel) ⟨i, hi⟩

private theorem rowSum_eq_partitionDegree {n : ℕ} (P : n.Partition) :
    (P.parts.sort (· ≥ ·)).sum = n := by
  rw [← Multiset.sum_coe, Multiset.sort_eq, P.parts_sum]

private theorem height_le_of_dominates {n : ℕ} (P Q : n.Partition)
    (h : TauCeti.Dominates P Q) (b : ℕ) (hQ : (ofPartition Q).colLen 0 ≤ b) :
    (ofPartition P).colLen 0 ≤ b := by
  let p := P.parts.sort (· ≥ ·)
  let q := Q.parts.sort (· ≥ ·)
  have hq : q.length ≤ b := by simpa [q, colLen_zero_ofPartition] using hQ
  have hle : q.sum ≤ (p.take b).sum := by
    have hb := (TauCeti.dominates_iff.mp h) b
    rwa [show (Q.parts.sort (· ≥ ·)).take b = q from List.take_of_length_le hq] at hb
  have hsum := congrArg List.sum (List.take_append_drop b p)
  rw [List.sum_append, show p.sum = n from rowSum_eq_partitionDegree P] at hsum
  have hqsum : q.sum = n := rowSum_eq_partitionDegree Q
  have hz : (p.drop b).sum = 0 := by omega
  have hdrop : p.drop b = [] := by
    cases hb : p.drop b with
    | nil => rfl
    | cons a t =>
      have ha : a ∈ p := List.mem_of_mem_drop (by rw [hb]; simp)
      have hpos : 0 < a := P.parts_pos (Multiset.mem_sort (· ≥ ·) |>.mp ha)
      simp [hb] at hz
      omega
  have hp : (p.drop b).length = p.length - b := List.length_drop
  rw [hdrop] at hp
  rw [colLen_zero_ofPartition, ← Multiset.length_sort (r := (· ≥ ·))]
  change p.length ≤ b
  simp only [List.length_nil] at hp
  omega

private theorem topRow_le_of_LR_pos {A B C : YoungDiagram} (h : 0 < LR.coefficient A B C) :
    C.rowLen 0 ≤ A.rowLen 0 + B.rowLen 0 := by
  obtain ⟨T⟩ := (Nat.card_pos_iff.mp h).1
  have hrow := T.sum_range_rowCount_of_lt (r := 0) (x := 1) (by decide)
  have htotal := T.val.sum_range_rowCount_eq_content 0
    (N := max (C.colLen 0) 1) (le_max_left _ _)
  have hl := Finset.sum_le_sum_of_subset (f := fun r ↦ T.val.rowCount r 0)
    (Finset.range_subset_range.mpr (le_max_right (C.colLen 0) 1))
  rw [htotal, congrFun T.property.1 0, Finset.sum_range_one] at hl
  rw [Finset.sum_range_one] at hrow
  have hr := rowLen_mono T.val.le 0
  omega

private theorem topRowNonlocal {C : YoungDiagram} (h : 0 < LR.coefficient left right C) :
    C.rowLen 0 ≤ 6 := by
  have h' := topRow_le_of_LR_pos h
  change _ ≤ (ofRowLens [3,3,2] (by decide)).rowLen 0 +
    (ofRowLens [3,3,3,1] (by decide)).rowLen 0 at h'
  rw [rowLen_ofRows, rowLen_ofRows] at h'
  exact h'

private theorem addCertificate {w : List ℕ} {hw : w.SortedGE} {P : YoungDiagram}
    (h : P.IsRimHook (ofRowLens w hw))
    (hGap : (ofRowLens w hw).card + 7 = P.card) (hP : P.colLen 0 ≤ w.length)
    (htop : P.rowLen 0 ≤ 6) :
    ∃ (a : ℕ) (b : Fin w.length), P.rimHookRows (ofRowLens w hw) = Finset.Icc a b.val ∧
      betaRows w b + 7 ≤ 6 + (w.length - 1) ∧
      ∀ i : Fin w.length, betaRows w i ≠ betaRows w b + 7 := by
  obtain ⟨a, b, hab, hrows⟩ := h.exists_rimHookRows_eq_Icc
  have hbr := (h.lt_colLen_of_rimHookRows_eq_Icc hrows).trans_le hP
  let bb : Fin w.length := ⟨b, hbr⟩
  have hcard := h.card_add_betaNumber hrows hbr
  have htop' : P.betaNumber w.length a ≤ 6 + (w.length - 1) := by
    have hh := P.rowLen_anti 0 a (Nat.zero_le _)
    rw [YoungDiagram.betaNumber_def]
    omega
  have hβ (i : Fin w.length) : (ofRowLens w hw).betaNumber w.length i = betaRows w i := by
    rw [YoungDiagram.betaNumber_def, rowLen_ofRows]
    rfl
  have hmov : P.betaNumber w.length a = betaRows w bb + 7 := by
    rw [← hβ]
    change P.betaNumber w.length a = (ofRowLens w hw).betaNumber w.length b + 7
    omega
  refine ⟨a, bb, hrows, hmov ▸ htop', ?_⟩
  intro i
  have hfree := h.betaNumber_ne_betaNumber_add hrows i.isLt hbr
  rw [hβ i, show (ofRowLens w hw).betaNumber w.length b = betaRows w bb from hβ bb,
    show P.card - (ofRowLens w hw).card = 7 by omega] at hfree
  exact hfree

private theorem higherStar_skew_iff (i j : ℕ) :
    (i,j) ∈ higherStar.cells \ right.cells ↔
      (i ≤ 1 ∧ 3 ≤ j ∧ j < 6) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 0) := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
  change j < (ofRowLens [6,6,4,1,1] (by decide)).rowLen i ∧
    ¬ j < (ofRowLens [3,3,3,1] (by decide)).rowLen i ↔ _
  rw [rowLen_ofRows, rowLen_ofRows]
  by_cases hi : i < 5
  · interval_cases i <;> simp <;> omega
  · rw [getElem?_neg [6,6,4,1,1] i (by simpa using hi)]
    simp
    omega

private def higherStarEntry (i j : ℕ) : ℕ :=
  if i = 1 ∧ 3 ≤ j ∧ j < 6 then 1
  else if (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 0) then 2 else 0

private theorem higherStarEntry_zero {i j : ℕ} (h : (i,j) ∉ higherStar.cells \ right.cells) :
    higherStarEntry i j = 0 := by
  unfold higherStarEntry
  rw [higherStar_skew_iff] at h
  split_ifs <;> omega

private def higherStarTableau : TauCeti.SkewSemistandardYoungTableau right higherStar where
  entry := higherStarEntry
  le := YoungDiagram.cells_subset_iff.mp (by decide)
  row_weak' {i j k} hj hleft hright := by
    have ha : (i,j) ∈ higherStar.cells \ right.cells :=
      Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr (higherStar.up_left_mem le_rfl hj.le hright),
        (YoungDiagram.mem_cells _).not.mpr hleft⟩
    have hb : (i,k) ∈ higherStar.cells \ right.cells :=
      Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hright, (YoungDiagram.mem_cells _).not.mpr
        (fun h ↦ hleft (right.up_left_mem le_rfl hj.le h))⟩
    rw [higherStar_skew_iff] at ha hb
    unfold higherStarEntry
    split_ifs <;> omega
  col_strict' {i k j} hik hleft hright := by
    have ha : (i,j) ∈ higherStar.cells \ right.cells :=
      Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr (higherStar.up_left_mem hik.le le_rfl hright),
        (YoungDiagram.mem_cells _).not.mpr hleft⟩
    have hb : (k,j) ∈ higherStar.cells \ right.cells :=
      Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hright, (YoungDiagram.mem_cells _).not.mpr
        (fun h ↦ hleft (right.up_left_mem hik.le le_rfl h))⟩
    rw [higherStar_skew_iff] at ha hb
    unfold higherStarEntry
    split_ifs <;> omega
  zeros_inner' h := higherStarEntry_zero (fun hc ↦ (Finset.mem_sdiff.mp hc).2 ((YoungDiagram.mem_cells _).mpr h))
  zeros' h := higherStarEntry_zero (fun hc ↦ h ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hc).1))

private theorem higherStar_skew_cells :
    higherStar.cells \ right.cells = {(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(4,0)} := by decide

private theorem higherStar_content (k : ℕ) : higherStarTableau.content k = left.rowLen k := by
  rw [TauCeti.SkewSemistandardYoungTableau.content_apply, higherStar_skew_cells]
  change (Finset.filter (fun p : ℕ × ℕ ↦ higherStarEntry p.1 p.2 = k)
    {(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(4,0)}).card =
      (ofRowLens [3,3,2] (by decide)).rowLen k
  rw [rowLen_ofRows]
  by_cases hk : k < 3
  · interval_cases k <;> decide
  · rw [getElem?_neg [3,3,2] k (by simpa using hk)]
    change (Finset.filter (fun p : ℕ × ℕ ↦ higherStarEntry p.1 p.2 = k) _).card = 0
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro c _ he
    unfold higherStarEntry at he
    split_ifs at he <;> omega

private theorem higherStar_word : higherStarTableau.readingWord = [0,0,0,1,1,1,2,2] := by
  rw [TauCeti.SkewSemistandardYoungTableau.readingWord_def,
    show higherStar.colLen 0 = 5 from height_ofRows [6,6,4,1,1] (by decide) (by decide)]
  have hrow (i : ℕ) : higherStarTableau.rowReadingWord i =
      ((List.range' ([3,3,3,1][i]?.getD 0) (([6,6,4,1,1][i]?.getD 0) - [3,3,3,1][i]?.getD 0)).map
        (higherStarEntry i)).reverse := by
    rw [TauCeti.SkewSemistandardYoungTableau.rowReadingWord_def]
    change ((List.range' ((ofRowLens [3,3,3,1] (by decide)).rowLen i)
      (((ofRowLens [6,6,4,1,1] (by decide)).rowLen i) -
        (ofRowLens [3,3,3,1] (by decide)).rowLen i)).map (higherStarEntry i)).reverse = _
    rw [rowLen_ofRows, rowLen_ofRows]
  rw [funext hrow]
  decide +kernel

private theorem higherStar_lattice : higherStarTableau.readingWord.IsLatticeWord := by
  rw [higherStar_word]
  apply List.isLatticeWord_iff.mpr
  intro word hw k
  let full : List ℕ := [0,0,0,1,1,1,2,2]
  change word <+: full at hw
  change word.count (k + 1) ≤ word.count k
  rw [List.prefix_iff_eq_take.mp hw]
  by_cases hk : k < 3
  · have finish : ∀ (n : Fin 9) (j : Fin 3), (full.take n).count (j.val + 1) ≤
        (full.take n).count j.val := by
      dsimp [full]
      decide +kernel
    exact finish ⟨word.length, hw.length_le.trans_lt (by decide)⟩ ⟨k, hk⟩
  · rw [List.count_eq_zero_of_not_mem]
    · exact Nat.zero_le _
    · intro h
      have hmem : k + 1 ∈ full := List.mem_of_mem_take h
      simp [full] at hmem
      omega

private def higherStarLR : TauCeti.LRTableau right higherStar left :=
  ⟨higherStarTableau, funext higherStar_content, higherStar_lattice⟩

private theorem higherStarLR_unique (T : TauCeti.LRTableau right higherStar left) :
    T = higherStarLR := by
  have top (j : ℕ) : T.val 0 j = 0 := Nat.le_zero.mp (T.entry_le 0 j)
  have mid (j : ℕ) (hj₁ : 3 ≤ j) (hj₂ : j < 6) : T.val 1 j = 1 := by
    have hh : (0,j) ∉ right := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      change ¬ j < (ofRowLens [3,3,3,1] (by decide)).rowLen 0
      rw [rowLen_ofRows]
      exact Nat.not_lt.mpr hj₁
    have hh' : (1,j) ∈ higherStar := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      change j < (ofRowLens [6,6,4,1,1] (by decide)).rowLen 1
      rw [rowLen_ofRows]
      exact hj₂
    have hc := T.val.col_strict (i₁ := 0) (i₂ := 1) (by decide) hh hh'
    rw [top] at hc
    exact Nat.le_antisymm (T.entry_le 1 j) hc
  have bot : T.val 2 3 = 2 := by
    have hh : (1,3) ∉ right := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      change ¬ 3 < (ofRowLens [3,3,3,1] (by decide)).rowLen 1
      rw [rowLen_ofRows]
      decide
    have hh' : (2,3) ∈ higherStar := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      change 3 < (ofRowLens [6,6,4,1,1] (by decide)).rowLen 2
      rw [rowLen_ofRows]
      decide
    have hc := T.val.col_strict (i₁ := 1) (i₂ := 2) (by decide) hh hh'
    rw [mid 3 (by decide) (by decide)] at hc
    exact Nat.le_antisymm (T.entry_le 2 3) hc
  have lastBound : T.val 4 0 < 3 := by
    have hh : right.rowLen 4 ≤ 0 := by
      change (ofRowLens [3,3,3,1] (by decide)).rowLen 4 ≤ 0
      rw [rowLen_ofRows]
      decide
    have hh' : 0 < higherStar.rowLen 4 := by
      change 0 < (ofRowLens [6,6,4,1,1] (by decide)).rowLen 4
      rw [rowLen_ofRows]
      decide
    have h := T.val.apply_lt_colLen_zero_of_content_le (fun k ↦ (congrFun T.property.1 k).le) hh hh'
    change _ < (ofRowLens [3,3,2] (by decide)).colLen 0 at h
    rwa [height_ofRows [3,3,2] (by decide) (by decide)] at h
  have last : T.val 4 0 = 2 := by
    have hc0 := congrFun T.property.1 0
    have hc1 := congrFun T.property.1 1
    change T.val.content 0 = (ofRowLens [3,3,2] (by decide)).rowLen 0 at hc0
    change T.val.content 1 = (ofRowLens [3,3,2] (by decide)).rowLen 1 at hc1
    rw [TauCeti.SkewSemistandardYoungTableau.content_apply, higherStar_skew_cells, rowLen_ofRows] at hc0 hc1
    have h₃ := mid 3 (by decide) (by decide)
    have h₄ := mid 4 (by decide) (by decide)
    have h₅ := mid 5 (by decide) (by decide)
    by_contra! h
    have hlast : T.val 4 0 = 0 ∨ T.val 4 0 = 1 := by omega
    rcases hlast with hlast | hlast
    · simp [top, h₃, h₄, h₅, bot, hlast, Finset.filter_insert] at hc0
    · simp [top, h₃, h₄, h₅, bot, hlast, Finset.filter_insert] at hc1
  apply Subtype.ext
  apply TauCeti.SkewSemistandardYoungTableau.ext
  intro i j
  change T.val i j = higherStarEntry i j
  by_cases h : (i,j) ∈ higherStar.cells \ right.cells
  · rcases (higherStar_skew_iff i j).mp h with ⟨hi, h₁, h₂⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · interval_cases i
      · simp [top, higherStarEntry]
      · simp [mid j h₁ h₂, higherStarEntry, h₁, h₂]
    · simpa [higherStarEntry] using bot
    · simpa [higherStarEntry] using last
  · rw [T.val.zeros_of_notMem_sdiff h, higherStarEntry_zero h]

private theorem higherStar_coefficient : LR.coefficient left right higherStar = 1 := by
  rw [LR.coefficient_comm, LR.coefficient, Nat.card_eq_one_iff_exists]
  exact ⟨higherStarLR, higherStarLR_unique⟩

private theorem witnessedRimHook {w v : List ℕ} {hw : w.SortedGE} {hv : v.SortedGE}
    (hLe : ofRowLens v hv ≤ ofRowLens w hw) (hNe : ofRowLens v hv ≠ ofRowLens w hw)
    {a b : ℕ} (hb : b < w.length)
    (hRows : ∀ i : Fin w.length, v[i.val]?.getD 0 < w[i.val]?.getD 0 ↔ a ≤ i ∧ i ≤ b)
    (hStep : ∀ i : Fin w.length, a ≤ i → i.val + 1 ≤ b →
      w[i.val+1]?.getD 0 = v[i.val]?.getD 0 + 1) :
    (ofRowLens w hw).IsRimHook (ofRowLens v hv) ∧
      (ofRowLens w hw).rimHookRows (ofRowLens v hv) = Finset.Icc a b := by
  have hrow (i : ℕ) : (ofRowLens v hv).rowLen i < (ofRowLens w hw).rowLen i ↔ a ≤ i ∧ i ≤ b := by
    rw [rowLen_ofRows, rowLen_ofRows]
    by_cases hi : i < w.length
    · exact hRows ⟨i, hi⟩
    · rw [getElem?_neg w i hi]
      simp only [Option.getD_none, Nat.not_lt_zero, false_iff]
      omega
  refine ⟨⟨hLe,hNe,?_,?_⟩,?_⟩
  · have hSet : {i | (ofRowLens v hv).rowLen i < (ofRowLens w hw).rowLen i} = Set.Icc a b :=
      Set.ext hrow
    rw [hSet]
    exact Set.ordConnected_Icc
  · intro i hi hi'
    rw [rowLen_ofRows, rowLen_ofRows]
    have hr := (hrow i).mp hi
    have hr' := (hrow (i+1)).mp hi'
    exact hStep ⟨i, hr.2.trans_lt hb⟩ hr.1 hr'.2
  · ext i
    rw [YoungDiagram.mem_rimHookRows, Finset.mem_Icc]
    exact hrow i

private theorem outerRim : outer.IsRimHook lower ∧ outer.rimHookRows lower = Finset.Icc 1 4 := by
  apply witnessedRimHook (w := [5,5,3,3,2]) (v := [5,2,2,1,1]) (hw := by decide) (hv := by decide)
    (YoungDiagram.cells_subset_iff.mp (by decide))
    (fun h ↦ (show lower.cells ≠ outer.cells by decide) (congrArg YoungDiagram.cells h))
  · decide
  · decide +kernel
  · decide +kernel

private theorem outerStarRim : outerStar.IsRimHook lowerStar ∧ outerStar.rimHookRows lowerStar = Finset.Icc 1 4 := by
  apply witnessedRimHook (w := [5,5,4,2,2]) (v := [5,3,1,1,1]) (hw := by decide) (hv := by decide)
    (YoungDiagram.cells_subset_iff.mp (by decide))
    (fun h ↦ (show lowerStar.cells ≠ outerStar.cells by decide) (congrArg YoungDiagram.cells h))
  · decide
  · decide +kernel
  · decide +kernel

private theorem higherStarRim :
    higherStar.IsRimHook lowerStar ∧ higherStar.rimHookRows lowerStar = Finset.Icc 0 2 := by
  apply witnessedRimHook (w := [6,6,4,1,1]) (v := [5,3,1,1,1]) (hw := by decide) (hv := by decide)
    (YoungDiagram.cells_subset_iff.mp (by decide))
    (fun h ↦ (show lowerStar.cells ≠ higherStar.cells by decide) (congrArg YoungDiagram.cells h))
  · decide
  · decide +kernel
  · decide +kernel

private theorem returnOuter {P : YoungDiagram} (h : P.IsRimHook lower)
    (hP : P.card = 18) (hHeight : P.colLen 0 ≤ 5)
    (hCoeff : 0 < LR.coefficient left right P) : P = outer := by
  obtain ⟨a, b, hb, htop, hfree⟩ :=
    addCertificate (hw := by decide) h (by rw [hP]; decide) hHeight (topRowNonlocal hCoeff)
  have pass : ∀ b : Fin 5, betaRows [5,2,2,1,1] b + 7 ≤ 10 →
      (∀ i : Fin 5, betaRows [5,2,2,1,1] i ≠ betaRows [5,2,2,1,1] b + 7) → b = 4 := by decide +kernel
  have hB : b = 4 := pass b htop hfree
  subst b
  exact h.eq_of_card_eq_of_rimHookRows_eq_Icc outerRim.1 (hP.trans (by decide : outer.card = 18).symm)
    hb outerRim.2

private theorem returnOuterStar {P : YoungDiagram} (h : P.IsRimHook lowerStar)
    (hP : P.card = 18) (hHeight : P.colLen 0 ≤ 5)
    (hCoeff : 0 < LR.coefficient left right P) : P = outerStar ∨ P = higherStar := by
  obtain ⟨a, b, hb, htop, hfree⟩ :=
    addCertificate (hw := by decide) h (by rw [hP]; decide) hHeight (topRowNonlocal hCoeff)
  have pass : ∀ b : Fin 5, betaRows [5,3,1,1,1] b + 7 ≤ 10 →
      (∀ i : Fin 5, betaRows [5,3,1,1,1] i ≠ betaRows [5,3,1,1,1] b + 7) → b = 4 ∨ b = 2 :=
    by decide +kernel
  rcases pass b htop hfree with rfl | rfl
  · exact Or.inl (h.eq_of_card_eq_of_rimHookRows_eq_Icc outerStarRim.1
      (hP.trans (by decide : outerStar.card = 18).symm) hb outerStarRim.2)
  · exact Or.inr (h.eq_of_card_eq_of_rimHookRows_eq_Icc higherStarRim.1
      (hP.trans (by decide : higherStar.card = 18).symm) hb higherStarRim.2)

private abbrev pLeft : Nat.Partition 8 := left.toPartition (by decide)
private abbrev pRight : Nat.Partition 10 := right.toPartition (by decide)
private abbrev pOuter : Nat.Partition 18 := outer.toPartition (by decide)
private abbrev pOuterStar : Nat.Partition 18 := outerStar.toPartition (by decide)
private abbrev pLower : Nat.Partition 11 := lower.toPartition (by decide)
private abbrev pLowerStar : Nat.Partition 11 := lowerStar.toPartition (by decide)
private abbrev pHigherStar : Nat.Partition 18 := higherStar.toPartition (by decide)

private theorem lowerGram_zero_of_noRemoval {n : ℕ} (p q : n.Partition)
    (h : ∀ (Q : YoungDiagram), Q.card + 7 = n → ¬ (ofPartition p).IsRimHook Q) :
    FirstOrder.lowerGram 7 p q = 0 := by
  classical
  unfold FirstOrder.lowerGram
  split
  · unfold FirstOrder.rimGram
    apply Finset.sum_eq_zero
    intro τ _
    have hz : FirstOrder.rimSign 7 p τ = 0 := by
      unfold FirstOrder.rimSign
      have hzero : ¬ ((n - 7) + 7 = n ∧ (ofPartition p).IsRimHook (ofPartition τ)) := by
        rintro ⟨hsize, hRim⟩
        apply h (ofPartition τ) _ hRim
        simpa only [card_ofPartition] using hsize
      rw [ite_eq_right hzero]
    rw [hz, zero_mul]
  · rfl

private theorem nonlocal_phi_eq_neg_return_sum (q : Nat.Partition 18) :
    FirstOrder.diagramPhi 7 left right (ofPartition q) =
      -(∑ p : Nat.Partition 18, FirstOrder.lrCoeff pLeft pRight p * FirstOrder.lowerGram 7 p q) := by
  rw [FirstOrder.diagramPhi_eq_phi 7 left right (ofPartition q)
    (by decide : left.card = 8) (by decide : right.card = 10) (card_ofPartition q),
    toPartition_ofPartition, FirstOrder.phi, ite_eq_right (by decide : ¬ 7 = 0)]
  have hL (θ : Nat.Partition 8) : FirstOrder.lowerGram 7 pLeft θ = 0 :=
    lowerGram_zero_of_noRemoval pLeft θ fun Q h ↦ by
      rw [ofPartition_toPartition]
      exact noRemovalLeft (h.trans (by decide : left.card = 8).symm)
  have hR (θ : Nat.Partition 10) : FirstOrder.lowerGram 7 pRight θ = 0 :=
    lowerGram_zero_of_noRemoval pRight θ fun Q h ↦ by
      rw [ofPartition_toPartition]
      exact noRemovalRight (h.trans (by decide : right.card = 10).symm)
  simp [hL, hR]

private theorem rimSign_zero_of_no_rim {n d : ℕ} {p : n.Partition} {z : d.Partition}
    (h : ¬ (ofPartition p).IsRimHook (ofPartition z)) : FirstOrder.rimSign 7 p z = 0 := by
  simp [FirstOrder.rimSign, h]

private theorem rimGram_single (p q : Nat.Partition 18) (z : Nat.Partition 11)
    (hu : ∀ W : YoungDiagram, W.card + 7 = 18 → (ofPartition q).IsRimHook W → W = ofPartition z) :
    FirstOrder.rimGram 7 p q = FirstOrder.rimSign 7 p z * FirstOrder.rimSign 7 q z := by
  classical
  rw [FirstOrder.rimGram, Finset.sum_eq_single z]
  · intro w _ hn
    have h : ¬ (ofPartition q).IsRimHook (ofPartition w) :=
      fun hw ↦ hn (YoungDiagram.ofPartition_injective (hu _ (by rw [card_ofPartition]) hw))
    rw [rimSign_zero_of_no_rim h, mul_zero]
  · simp

private theorem nonlocalReturnTerm_zero (p q : Nat.Partition 18) (z : Nat.Partition 11)
    (hu : ∀ W : YoungDiagram, W.card + 7 = 18 → (ofPartition q).IsRimHook W → W = ofPartition z)
    (hNoReturn : TauCeti.StrictlyDominates p q → 0 < LR.coefficient left right (ofPartition p) →
      ¬ (ofPartition p).IsRimHook (ofPartition z)) :
    FirstOrder.lrCoeff pLeft pRight p * FirstOrder.lowerGram 7 p q = 0 := by
  classical
  by_cases hdom : TauCeti.StrictlyDominates p q
  · by_cases hcoeff : LR.coefficient left right (ofPartition p) = 0
    · simp [FirstOrder.lrCoeff, hcoeff]
    · rw [FirstOrder.lowerGram, ite_eq_left hdom, rimGram_single p q z hu,
        rimSign_zero_of_no_rim (hNoReturn hdom (Nat.pos_of_ne_zero hcoeff)), zero_mul, mul_zero]
  · rw [FirstOrder.lowerGram, ite_eq_right hdom, mul_zero]

private theorem uniqueLowerPartition (W : YoungDiagram) (h : W.card + 7 = 18)
    (hRim : (ofPartition pOuter).IsRimHook W) : W = ofPartition pLower := by
  rw [ofPartition_toPartition] at hRim ⊢
  exact uniqueRemovalOuter (h.trans (by decide : outer.card = 18).symm) hRim

private theorem uniqueLowerStarPartition (W : YoungDiagram) (h : W.card + 7 = 18)
    (hRim : (ofPartition pOuterStar).IsRimHook W) : W = ofPartition pLowerStar := by
  rw [ofPartition_toPartition] at hRim ⊢
  exact uniqueRemovalOuterStar (h.trans (by decide : outerStar.card = 18).symm) hRim

private theorem diagramPhi_nonlocal : FirstOrder.diagramPhi 7 left right outer = 0 := by
  rw [← ofPartition_toPartition (by decide : outer.card = 18), nonlocal_phi_eq_neg_return_sum]
  rw [Finset.sum_eq_zero]
  · simp
  · intro p _
    apply nonlocalReturnTerm_zero p pOuter pLower uniqueLowerPartition
    intro hd hc h
    have hgt := TauCeti.strictlyDominates_iff.mp hd
    have h5 : (ofPartition pOuter).colLen 0 ≤ 5 := by
      rw [ofPartition_toPartition]
      exact (height_ofRows [5,5,3,3,2] (by decide) (by decide)).le
    have hHeight := height_le_of_dominates p pOuter hgt.1 5 h5
    rw [ofPartition_toPartition] at h
    have heq := returnOuter h (card_ofPartition p) hHeight hc
    apply hgt.2
    exact YoungDiagram.ofPartition_injective (heq.trans (ofPartition_toPartition _).symm)

private theorem higherStar_dominates : TauCeti.StrictlyDominates pHigherStar pOuterStar := by
  apply TauCeti.strictlyDominates_iff.mpr
  constructor
  · apply TauCeti.dominates_iff_forall_fin.mpr
    simp only [← YoungDiagram.rowLens_ofPartition_eq_sort_parts,
      ofPartition_toPartition]
    change ∀ k : Fin 19, (((ofRowLens [5,5,4,2,2] (by decide)).rowLens).take k).sum ≤
      (((ofRowLens [6,6,4,1,1] (by decide)).rowLens).take k).sum
    rw [YoungDiagram.rowLens_ofRowLens_eq_self (by decide), YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    decide +kernel
  · intro h
    have hh := congrArg (fun p : Nat.Partition 18 ↦ (ofPartition p).cells) h
    simp only [ofPartition_toPartition] at hh
    exact (show higherStar.cells ≠ outerStar.cells by decide) hh

private theorem rimSign_outerStar :
    FirstOrder.rimSign 7 pOuterStar pLowerStar = -1 := by
  classical
  unfold FirstOrder.rimSign
  rw [ite_eq_left (by simpa only [ofPartition_toPartition] using And.intro (by decide : 11 + 7 = 18) outerStarRim.1)]
  simp only [ofPartition_toPartition, rimHookHeight_eq_sub outerStarRim.2]
  decide

private theorem rimSign_higherStar :
    FirstOrder.rimSign 7 pHigherStar pLowerStar = 1 := by
  classical
  unfold FirstOrder.rimSign
  rw [ite_eq_left (by simpa only [ofPartition_toPartition] using And.intro (by decide : 11 + 7 = 18) higherStarRim.1)]
  simp only [ofPartition_toPartition, rimHookHeight_eq_sub higherStarRim.2]
  decide

private theorem diagramPhi_nonlocalStar : FirstOrder.diagramPhi 7 left right outerStar = 1 := by
  classical
  rw [← ofPartition_toPartition (by decide : outerStar.card = 18), nonlocal_phi_eq_neg_return_sum]
  rw [Finset.sum_eq_single pHigherStar]
  · rw [FirstOrder.lowerGram, ite_eq_left higherStar_dominates,
      rimGram_single pHigherStar pOuterStar pLowerStar uniqueLowerStarPartition,
      rimSign_higherStar, rimSign_outerStar]
    simp [FirstOrder.lrCoeff, higherStar_coefficient]
  · intro p _ hn
    apply nonlocalReturnTerm_zero p pOuterStar pLowerStar uniqueLowerStarPartition
    intro hd hc h
    have hgt := TauCeti.strictlyDominates_iff.mp hd
    have h5 : (ofPartition pOuterStar).colLen 0 ≤ 5 := by
      rw [ofPartition_toPartition]
      exact (height_ofRows [5,5,4,2,2] (by decide) (by decide)).le
    have hHeight := height_le_of_dominates p pOuterStar hgt.1 5 h5
    rw [ofPartition_toPartition] at h
    rcases returnOuterStar h (card_ofPartition p) hHeight hc with heq | heq
    · exact hgt.2 (YoungDiagram.ofPartition_injective (heq.trans (ofPartition_toPartition _).symm))
    · exact hn (YoungDiagram.ofPartition_injective (heq.trans (ofPartition_toPartition _).symm))
  · simp

/-- The two unstretched first-order coefficients in the nonlocality example. -/
theorem nonlocalExample_diagramPhi :
    let lam := YoungDiagram.ofRowLens [3,3,2] (by decide)
    let μ := YoungDiagram.ofRowLens [3,3,3,1] (by decide)
    let ν := YoungDiagram.ofRowLens [5,5,3,3,2] (by decide)
    let νStar := YoungDiagram.ofRowLens [5,5,4,2,2] (by decide)
    FirstOrder.diagramPhi 7 lam μ ν = 0 ∧ FirstOrder.diagramPhi 7 lam μ νStar = 1 :=
  ⟨diagramPhi_nonlocal, diagramPhi_nonlocalStar⟩

end QtSelection.Examples
