import QtSelection.FirstOrder.NonlocalExample
import QtSelection.Geometry.Replication.ConditionalReplication
import QtSelection.LR.Horn.Spectra.TwoBlockHornComplete

/-!
# Nonlocality of the actual cell selection

The two triples have the same hook and the same row and
column lengths at the distinguished output cell. The actual first-order
coefficients at length seven force opposite choices for that cell.
-/

namespace QtSelection.Examples

open AlgebraicGeometry FirstOrder Geometry.Character Geometry.MonomialChart.Atlas
  LR.Horn _root_.QtSelection.Macdonald

def nonlocalTriple : DiagramTriple where
  left := YoungDiagram.ofRowLens [3, 3, 2] (by decide)
  right := YoungDiagram.ofRowLens [3, 3, 3, 1] (by decide)
  output := YoungDiagram.ofRowLens [5, 5, 3, 3, 2] (by decide)

def nonlocalStarTriple : DiagramTriple where
  left := nonlocalTriple.left
  right := nonlocalTriple.right
  output := YoungDiagram.ofRowLens [5, 5, 4, 2, 2] (by decide)

/-- The output cell in the second row and second column, with zero-based coordinates `(1,1)`. -/
def nonlocalOutputCell : Role × (ℕ × ℕ) := (.output, (1, 1))

private def taggedHook (T : DiagramTriple) (p : Role × (ℕ × ℕ)) : Hook :=
  hook (T.diagram p.1) p.2

private def hasUniqueLengthSeven (T : DiagramTriple) : Prop :=
  T.taggedCells.filter (fun p ↦ hookDegree (taggedHook T p) = 7) = {nonlocalOutputCell}

private theorem nonlocal_uniqueLengthSeven : hasUniqueLengthSeven nonlocalTriple := by
  simp only [hasUniqueLengthSeven, taggedHook, hookDegree, hook, arm, leg,
    YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
  decide

private theorem nonlocalStar_uniqueLengthSeven : hasUniqueLengthSeven nonlocalStarTriple := by
  simp only [hasUniqueLengthSeven, taggedHook, hookDegree, hook, arm, leg,
    YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
  decide

/-- The observed hook, row length, and column length are identical at the
distinguished cells in the two output shapes. -/
theorem nonlocalExample_sameCellData :
    hook nonlocalTriple.output (1, 1) = (3, 3) ∧ hook nonlocalStarTriple.output (1, 1) = (3, 3) ∧
      nonlocalTriple.output.rowLen 1 = 5 ∧ nonlocalStarTriple.output.rowLen 1 = 5 ∧
      nonlocalTriple.output.colLen 1 = 5 ∧ nonlocalStarTriple.output.colLen 1 = 5 := by
  simp only [hook, arm, leg, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
  decide

private theorem lengthSeven_singletonFilter (T : DiagramTriple) (hUnique : hasUniqueLengthSeven T)
    (S : Finset (Role × (ℕ × ℕ))) (hS : S ⊆ T.taggedCells) (r : Role) :
    S.filter (fun p ↦ p.1 = r ∧ hookDegree (taggedHook T p) = 7) =
      ({nonlocalOutputCell} : Finset (Role × (ℕ × ℕ))).filter (fun p ↦ p ∈ S ∧ p.1 = r) := by
  ext p
  rw [Finset.mem_filter, Finset.mem_filter]
  have hCell : p ∈ T.taggedCells ∧ hookDegree (taggedHook T p) = 7 ↔
      p ∈ ({nonlocalOutputCell} : Finset (Role × (ℕ × ℕ))) := by
    simpa only [Finset.mem_filter] using Finset.ext_iff.mp hUnique p
  exact ⟨fun h ↦ ⟨hCell.mp ⟨hS h.1, h.2.2⟩, h.1, h.2.1⟩,
    fun h ↦ ⟨h.2.1, h.2.2, (hCell.mpr h.1).2⟩⟩

private theorem selected_lengthSeven (T : DiagramTriple) (hUnique : hasUniqueLengthSeven T)
    (S : Finset (Role × (ℕ × ℕ))) (hS : S ⊆ T.taggedCells) :
    hookLengthExponents (T.selectedCellHookTable S) 7 = if nonlocalOutputCell ∈ S then 1 else 0 := by
  have hCount (r : Role) :
      Finsupp.mapDomain hookDegree (cellHookTable (S.filter fun p ↦ p.1 = r) (taggedHook T)) 7 =
        ((S.filter fun p ↦ p.1 = r ∧ hookDegree (taggedHook T p) = 7).card : ℤ) := by
    simp only [cellHookTable, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single,
      Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [← Finset.sum_filter, Finset.filter_filter]
    simp
  change Finsupp.mapDomain hookDegree
    (cellHookTable (S.filter fun p ↦ p.1 = .output) (taggedHook T) -
      cellHookTable (S.filter fun p ↦ p.1 = .left) (taggedHook T) -
      cellHookTable (S.filter fun p ↦ p.1 = .right) (taggedHook T)) 7 = _
  simp only [Finsupp.mapDomain_sub, Finsupp.sub_apply, hCount, lengthSeven_singletonFilter T hUnique S hS]
  by_cases hMem : nonlocalOutputCell ∈ S <;>
    simp [Finset.filter_singleton, hMem, show nonlocalOutputCell.1 = .output from rfl]

private theorem diagramPhi_seven_eq_selected (T : DiagramTriple) (hUnique : hasUniqueLengthSeven T)
    (S : Finset (Role × (ℕ × ℕ))) (hS : S ⊆ T.taggedCells)
    (hProduct : stableStructureCoeff T.left T.right T.output = T.selectedCellProduct S) :
    diagramPhi 7 T.left T.right T.output = if nonlocalOutputCell ∈ S then 1 else 0 := by
  rw [T.selectedCellProduct_eq_hookProduct S] at hProduct
  rw [← diagramPhiTable_apply, stableStructureCoeff_hookLengthExponents _ _ _ _ hProduct,
    selected_lengthSeven T hUnique S hS]

/-- Every correct choice on the original triple omits the distinguished
cell, and every correct choice on the second triple contains it. -/
theorem nonlocalExample_allSelections :
    (∀ S ⊆ nonlocalTriple.taggedCells,
      stableStructureCoeff nonlocalTriple.left nonlocalTriple.right nonlocalTriple.output =
        nonlocalTriple.selectedCellProduct S → nonlocalOutputCell ∉ S) ∧
    (∀ S ⊆ nonlocalStarTriple.taggedCells,
      stableStructureCoeff nonlocalStarTriple.left nonlocalStarTriple.right nonlocalStarTriple.output =
        nonlocalStarTriple.selectedCellProduct S → nonlocalOutputCell ∈ S) := by
  obtain ⟨h₀, h₁⟩ := nonlocalExample_diagramPhi
  constructor
  · intro S hS hProduct hCell
    have h := diagramPhi_seven_eq_selected nonlocalTriple nonlocal_uniqueLengthSeven S hS hProduct
    change diagramPhi 7 nonlocalTriple.left nonlocalTriple.right nonlocalTriple.output = 0 at h₀
    simp [h₀, hCell] at h
  · intro S hS hProduct
    by_contra hCell
    have h := diagramPhi_seven_eq_selected nonlocalStarTriple nonlocalStar_uniqueLengthSeven S hS hProduct
    change diagramPhi 7 nonlocalStarTriple.left nonlocalStarTriple.right nonlocalStarTriple.output = 1 at h₁
    simp [h₁, hCell] at h

private def nonlocalOutput (star : Bool) : YoungDiagram :=
  if star then nonlocalStarTriple.output else nonlocalTriple.output

private def fifthCell (star : Bool) : ℕ × ℕ := if star then (2, 3) else (3, 2)

private def skewCells (star : Bool) : Fin 8 → ℕ × ℕ :=
  ![(0, 4), (0, 3), (1, 4), (1, 3), fifthCell star, (3, 1), (4, 1), (4, 0)]

private theorem skewCells_image (star : Bool) :
    (nonlocalOutput star).cells \ nonlocalTriple.right.cells = Finset.univ.image (skewCells star) := by
  cases star <;> decide +kernel

private theorem skewCell_mem (star : Bool) (i : Fin 8) :
    skewCells star i ∈ (nonlocalOutput star).cells \ nonlocalTriple.right.cells := by
  rw [skewCells_image]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private theorem cell_bounds_of_skew {star : Bool} {p : ℕ × ℕ}
    (hp : p ∈ (nonlocalOutput star).cells \ nonlocalTriple.right.cells) :
    p ∈ nonlocalOutput star ∧ p ∉ nonlocalTriple.right := by
  simpa only [Finset.mem_sdiff, YoungDiagram.mem_cells] using hp

private def nonlocalEntry (star : Bool) (i j : ℕ) : ℕ :=
  if (i, j) = (1, 4) ∨ (i, j) = (1, 3) ∨ (i, j) = (4, 0) then 1
  else if (i, j) = fifthCell star ∨ (i, j) = (4, 1) then 2 else 0

private theorem nonlocalEntry_zero (star : Bool) (i j : ℕ)
    (h : (i, j) ∉ (nonlocalOutput star).cells \ nonlocalTriple.right.cells) :
    nonlocalEntry star i j = 0 := by
  unfold nonlocalEntry
  split_ifs with hOne hTwo
  · exfalso
    rcases hOne with hOne | hOne | hOne
    · exact h (hOne ▸ skewCell_mem star 2)
    · exact h (hOne ▸ skewCell_mem star 3)
    · exact h (hOne ▸ skewCell_mem star 7)
  · exfalso
    rcases hTwo with hTwo | hTwo
    · exact h (hTwo ▸ skewCell_mem star 4)
    · exact h (hTwo ▸ skewCell_mem star 6)
  · rfl

private theorem rowWeakEntry (star : Bool) (a b : Fin 8)
    (hRow : (skewCells star a).1 = (skewCells star b).1)
    (hCol : (skewCells star a).2 < (skewCells star b).2) :
    nonlocalEntry star (skewCells star a).1 (skewCells star a).2 ≤
      nonlocalEntry star (skewCells star b).1 (skewCells star b).2 := by
  revert a b
  cases star <;> decide +kernel

private theorem colStrictEntry (star : Bool) (a b : Fin 8)
    (hRow : (skewCells star a).1 < (skewCells star b).1)
    (hCol : (skewCells star a).2 = (skewCells star b).2) :
    nonlocalEntry star (skewCells star a).1 (skewCells star a).2 <
      nonlocalEntry star (skewCells star b).1 (skewCells star b).2 := by
  revert a b
  cases star <;> decide +kernel

private def nonlocalSkewTableau (star : Bool) :
    TauCeti.SkewSemistandardYoungTableau nonlocalTriple.right (nonlocalOutput star) where
  entry := nonlocalEntry star
  le := YoungDiagram.cells_subset_iff.mp (by cases star <;> decide)
  row_weak' {i j k} hj hLeft hRight := by
    have hA : (i, j) ∈ (nonlocalOutput star).cells \ nonlocalTriple.right.cells := by
      rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
      exact ⟨(nonlocalOutput star).up_left_mem le_rfl hj.le hRight, hLeft⟩
    have hB : (i, k) ∈ (nonlocalOutput star).cells \ nonlocalTriple.right.cells := by
      rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
      exact ⟨hRight, fun h ↦ hLeft (nonlocalTriple.right.up_left_mem le_rfl hj.le h)⟩
    rw [skewCells_image] at hA hB
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hA
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hB
    have h := rowWeakEntry star a b (by rw [ha, hb]) (by simpa only [ha, hb] using hj)
    simpa only [ha, hb] using h
  col_strict' {i k j} hk hTop hBottom := by
    have hA : (i, j) ∈ (nonlocalOutput star).cells \ nonlocalTriple.right.cells := by
      rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
      exact ⟨(nonlocalOutput star).up_left_mem hk.le le_rfl hBottom, hTop⟩
    have hB : (k, j) ∈ (nonlocalOutput star).cells \ nonlocalTriple.right.cells := by
      rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
      exact ⟨hBottom, fun h ↦ hTop (nonlocalTriple.right.up_left_mem hk.le le_rfl h)⟩
    rw [skewCells_image] at hA hB
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hA
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hB
    have h := colStrictEntry star a b (by simpa only [ha, hb] using hk) (by rw [ha, hb])
    simpa only [ha, hb] using h
  zeros_inner' h := nonlocalEntry_zero star _ _ fun hm ↦ (cell_bounds_of_skew hm).2 h
  zeros' h := nonlocalEntry_zero star _ _ fun hm ↦ h (cell_bounds_of_skew hm).1

private theorem readingWord_skewCells (star : Bool)
    (T : TauCeti.SkewSemistandardYoungTableau nonlocalTriple.right (nonlocalOutput star)) :
    T.readingWord = (List.finRange 8).map fun i ↦ T (skewCells star i).1 (skewCells star i).2 := by
  have height : (nonlocalOutput star).colLen 0 = 5 := by
    rw [YoungDiagram.colLen_eq_card]
    cases star <;> decide +kernel
  have hRight (i : ℕ) : nonlocalTriple.right.rowLen i = [3, 3, 3, 1][i]?.getD 0 :=
    rowLen_ofRows _ (by decide) i
  have hOut (i : ℕ) : (nonlocalOutput star).rowLen i =
      (if star then [5, 5, 4, 2, 2] else [5, 5, 3, 3, 2])[i]?.getD 0 := by
    cases star <;> exact rowLen_ofRows _ (by decide) i
  have hReader : T.rowReadingWord = fun i ↦
      ((List.range' ([3, 3, 3, 1][i]?.getD 0)
        ((if star then [5, 5, 4, 2, 2] else [5, 5, 3, 3, 2])[i]?.getD 0 -
          [3, 3, 3, 1][i]?.getD 0)).map (T i)).reverse := by
    funext i
    rw [TauCeti.SkewSemistandardYoungTableau.rowReadingWord_def, hRight, hOut]
  rw [TauCeti.SkewSemistandardYoungTableau.readingWord_def, height, hReader]
  cases star <;> rfl

private def nonlocalReadingWord : List ℕ := [0, 0, 1, 1, 2, 0, 2, 1]

private theorem nonlocalReadingWord_lattice : nonlocalReadingWord.IsLatticeWord := by
  apply List.isLatticeWord_iff.mpr
  intro word hw k
  rw [List.prefix_iff_eq_take.mp hw]
  by_cases hk : k < 3
  · have hCheck : ∀ (n : Fin 9) (j : Fin 3),
        (nonlocalReadingWord.take n).count (j.val + 1) ≤ (nonlocalReadingWord.take n).count j.val := by
      decide +kernel
    exact hCheck ⟨word.length, hw.length_le.trans_lt (by decide)⟩ ⟨k, hk⟩
  · rw [List.count_eq_zero_of_not_mem]
    · exact Nat.zero_le _
    · intro h
      have hmem : k + 1 ∈ nonlocalReadingWord := List.mem_of_mem_take h
      simp [nonlocalReadingWord] at hmem
      omega

private def nonlocalLRTableau (star : Bool) :
    TauCeti.LRTableau nonlocalTriple.right (nonlocalOutput star) nonlocalTriple.left :=
  ⟨nonlocalSkewTableau star, by
    have hw : (nonlocalSkewTableau star).readingWord = nonlocalReadingWord := by
      rw [readingWord_skewCells]
      cases star <;> decide +kernel
    refine ⟨funext fun k ↦ ?_, hw ▸ nonlocalReadingWord_lattice⟩
    rw [← TauCeti.SkewSemistandardYoungTableau.count_readingWord, hw,
      show nonlocalTriple.left.rowLen k = [3, 3, 2][k]?.getD 0 from rowLen_ofRows _ (by decide) k]
    by_cases hk : k < 3
    · exact (show ∀ j : Fin 3, nonlocalReadingWord.count j.val = [3, 3, 2][j.val]?.getD 0 by
        decide +kernel) ⟨k, hk⟩
    · rw [getElem?_neg _ _ (by simpa using hk)]
      apply List.count_eq_zero_of_not_mem
      intro hMem
      simp [nonlocalReadingWord] at hMem
      omega⟩

private theorem nonlocalLR_unique (star : Bool)
    (T : TauCeti.LRTableau nonlocalTriple.right (nonlocalOutput star) nonlocalTriple.left) :
    T = nonlocalLRTableau star := by
  let v : Fin 8 → ℕ := fun i ↦ T.val (skewCells star i).1 (skewCells star i).2
  have hWord : T.val.readingWord = [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] :=
    readingWord_skewCells star T.val
  have htopleft : v 0 = 0 := Nat.eq_zero_of_le_zero (T.entry_le 0 4)
  have htopright : v 1 = 0 := Nat.eq_zero_of_le_zero (T.entry_le 0 3)
  have hColumn (a b : Fin 8)
      (hRow : (skewCells star a).1 < (skewCells star b).1)
      (hCol : (skewCells star a).2 = (skewCells star b).2) : v a < v b := by
    have hTop := (cell_bounds_of_skew (skewCell_mem star a)).2
    have hBottom := (cell_bounds_of_skew (skewCell_mem star b)).1
    rcases ha : skewCells star a with ⟨i, j⟩
    rcases hb : skewCells star b with ⟨k, l⟩
    simp only [ha, hb] at hRow hCol hTop hBottom
    change j = l at hCol
    subst l
    exact (by simpa only [v, ha, hb] using T.val.col_strict hRow hTop hBottom)
  have hRow (a b : Fin 8)
      (hRow : (skewCells star a).1 = (skewCells star b).1)
      (hCol : (skewCells star a).2 < (skewCells star b).2) : v a ≤ v b := by
    have hRight := (cell_bounds_of_skew (skewCell_mem star b)).1
    rcases ha : skewCells star a with ⟨i, j⟩
    rcases hb : skewCells star b with ⟨k, l⟩
    simp only [ha, hb] at hRow hCol hRight
    change i = k at hRow
    subst k
    exact (by simpa only [v, ha, hb] using T.val.row_weak hCol hRight)
  have hsecondLeft : v 2 = 1 := by
    have hAbove := hColumn 0 2 (by cases star <;> decide) (by cases star <;> decide)
    have hBound : v 2 ≤ 1 := T.entry_le 1 4
    omega
  have hsecondRight : v 3 = 1 := by
    have hAbove := hColumn 1 3 (by cases star <;> decide) (by cases star <;> decide)
    have hBound : v 3 ≤ 1 := T.entry_le 1 3
    omega
  rw [htopleft, htopright, hsecondLeft, hsecondRight] at hWord
  have hCount (k : ℕ) : ([0, 0, 1, 1, v 4, v 5, v 6, v 7] : List ℕ).count k =
      [3, 3, 2][k]?.getD 0 := by
    rw [← hWord, TauCeti.SkewSemistandardYoungTableau.count_readingWord, congrFun T.property.1 k]
    exact rowLen_ofRows _ (by decide) k
  have hTailBound (j : Fin 8) : v j < 3 := by
    have hMem : v j ∈ T.val.readingWord := by
      rw [readingWord_skewCells]
      exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    have hPositive := List.count_pos_iff.mpr hMem
    rw [TauCeti.SkewSemistandardYoungTableau.count_readingWord, congrFun T.property.1 (v j),
      show nonlocalTriple.left.rowLen (v j) = [3, 3, 2][v j]?.getD 0 from rowLen_ofRows _ (by decide) (v j)] at hPositive
    by_contra! h
    rw [getElem?_neg _ _ (by simpa using h)] at hPositive
    simp at hPositive
  have hFifth : v 5 ≤ v 4 ∨ v 4 = 2 := by
    cases star
    · exact Or.inl (hRow 5 4 (by decide) (by decide))
    · have h := hColumn 3 4 (by decide) (by decide)
      have hb := hTailBound 4
      exact Or.inr (by omega)
  have hSixth : v 5 < v 6 := hColumn 5 6 (by cases star <;> decide) (by cases star <;> decide)
  have hLast : v 7 ≤ v 6 := hRow 7 6 (by cases star <;> decide) (by cases star <;> decide)
  have hWordLattice := List.isLatticeWord_iff.mp T.property.2
  have hFirstPrefix := hWordLattice _ (List.take_prefix 5 T.val.readingWord) 0
  have hSecondPrefix := hWordLattice _ (List.take_prefix 6 T.val.readingWord) 0
  rw [hWord] at hFirstPrefix hSecondPrefix
  have hChecks : ∀ a b c d : Fin 3,
      let w := [0, 0, 1, 1, a.val, b.val, c.val, d.val]
      w.count 0 = 3 → w.count 1 = 3 → w.count 2 = 2 →
      ((w.take 5).count 1 ≤ (w.take 5).count 0) →
      ((w.take 6).count 1 ≤ (w.take 6).count 0) →
      (b.val ≤ a.val ∨ a.val = 2) → b.val < c.val → d.val ≤ c.val →
      a.val = 2 ∧ b.val = 0 ∧ c.val = 2 ∧ d.val = 1 := by
    decide +kernel
  have hTail := hChecks ⟨v 4, hTailBound 4⟩ ⟨v 5, hTailBound 5⟩
    ⟨v 6, hTailBound 6⟩ ⟨v 7, hTailBound 7⟩
    (hCount 0) (hCount 1) (hCount 2) hFirstPrefix hSecondPrefix hFifth hSixth hLast
  have hEntries : ∀ i : Fin 8, v i = nonlocalEntry star (skewCells star i).1 (skewCells star i).2 := by
    intro i
    cases star <;> fin_cases i <;>
      first
      | exact htopleft
      | exact htopright
      | exact hsecondLeft
      | exact hsecondRight
      | exact hTail.1
      | exact hTail.2.1
      | exact hTail.2.2.1
      | exact hTail.2.2.2
  apply Subtype.ext
  apply TauCeti.SkewSemistandardYoungTableau.ext
  intro i j
  change T.val i j = nonlocalEntry star i j
  by_cases h : (i, j) ∈ (nonlocalOutput star).cells \ nonlocalTriple.right.cells
  · rw [skewCells_image] at h
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
    simpa only [v, hk] using hEntries k
  · rw [T.val.zeros_of_notMem_sdiff h, nonlocalEntry_zero star i j h]

private theorem nonlocalCoefficient (star : Bool) :
    LR.coefficient nonlocalTriple.left nonlocalTriple.right (nonlocalOutput star) = 1 := by
  rw [LR.coefficient_comm, LR.coefficient, Nat.card_eq_one_iff_exists]
  exact ⟨nonlocalLRTableau star, nonlocalLR_unique star⟩

/-- Both nonlocality triples have Littlewood–Richardson multiplicity one. -/
theorem nonlocalExample_lrOne :
    LR.coefficient nonlocalTriple.left nonlocalTriple.right nonlocalTriple.output = 1 ∧
      LR.coefficient nonlocalStarTriple.left nonlocalStarTriple.right nonlocalStarTriple.output = 1 :=
  ⟨nonlocalCoefficient false, nonlocalCoefficient true⟩

end QtSelection.Examples
