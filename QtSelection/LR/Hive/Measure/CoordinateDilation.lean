import QtSelection.LR.Hive.Fulton.Measure
import QtSelection.LR.Cone.Support
import QtSelection.LR.Hive.Measure.Attachments
import QtSelection.Macdonald.Duality.LRConjugation

/-!
# Coordinate dilation of boundary exits

Dilating the exit coordinates repeats each row of the boundary diagrams,
without scaling any exit density. Transposition turns that operation into
ordinary stretching, so it preserves multiplicity one at every positive
integer refinement.
-/

namespace QtSelection.LR.Hive.Measure

/-- Vertically dilate a Young diagram by repeating each of its rows. -/
def repeatRows (a : ℕ) (p : YoungDiagram) : YoungDiagram :=
  (stretch a p.transpose).transpose

theorem rowLen_repeatRows_block (p : YoungDiagram) {a j e : ℕ} (he : e < a) :
    (repeatRows a p).rowLen (a * j + e) = p.rowLen j := by
  rw [repeatRows, YoungDiagram.rowLen_transpose, colLen_stretch_block _ he,
    YoungDiagram.colLen_transpose]

theorem rowLen_repeatRows (p : YoungDiagram) {a : ℕ} (ha : 0 < a) (i : ℕ) :
    (repeatRows a p).rowLen i = p.rowLen (i / a) := by
  have h := rowLen_repeatRows_block p (j := i / a) (Nat.mod_lt i ha)
  rwa [Nat.div_add_mod] at h

@[simp] theorem colLen_repeatRows (a : ℕ) (p : YoungDiagram) (i : ℕ) :
    (repeatRows a p).colLen i = a * p.colLen i := by
  rw [repeatRows, YoungDiagram.colLen_transpose, rowLen_stretch, YoungDiagram.rowLen_transpose]

/-- The gap between the consecutive padded rows at a positive coordinate. -/
def rowGap (p : YoungDiagram) (i : ℕ) : ℤ :=
  (p.rowLen (i - 1) : ℤ) - (p.rowLen i : ℤ)

/-- An original exit density is unchanged at its dilated coordinate. -/
theorem rowGap_repeatRows_at_mul (p : YoungDiagram) {a i : ℕ} (ha : 0 < a) (hi : 0 < i) :
    rowGap (repeatRows a p) (a * i) = rowGap p i := by
  have hDecomp : a * i - 1 = a * (i - 1) + (a - 1) := by
    have he : i = i - 1 + 1 := by omega
    nth_rw 1 [he]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  unfold rowGap
  rw [hDecomp, rowLen_repeatRows_block p (by omega : a - 1 < a)]
  have h := rowLen_repeatRows_block p (j := i) ha
  rw [Nat.add_zero] at h
  rw [h]

/-- No nonzero exit density is inserted between successive dilated
coordinates. -/
theorem rowGap_repeatRows_between (p : YoungDiagram) {a i e : ℕ} (he₀ : 0 < e) (hea : e < a) :
    rowGap (repeatRows a p) (a * i + e) = 0 := by
  have he : a * i + e - 1 = a * i + (e - 1) := by omega
  unfold rowGap
  rw [he, rowLen_repeatRows_block p (by omega : e - 1 < a), rowLen_repeatRows_block p hea, sub_self]

/-- Move each exit to its coordinate multiple, keeping its density. -/
def dilateExitCoordinate (a : ℕ) (e : ℕ → ℝ) (i : ℕ) : ℝ :=
  if a ∣ i then e (i / a) else 0

/-- The positive-coordinate gap of the repeated boundary is precisely
the coordinate dilation of the original gap. -/
theorem rowGap_repeatRows (p : YoungDiagram) {a i : ℕ} (ha : 0 < a) (hi : 0 < i) :
    (rowGap (repeatRows a p) i : ℝ) =
      dilateExitCoordinate a (fun j ↦ (rowGap p j : ℝ)) i := by
  by_cases hDiv : a ∣ i
  · obtain ⟨j, rfl⟩ := hDiv
    have hj : 0 < j := by
      by_contra! hh
      rw [Nat.eq_zero_of_le_zero hh, Nat.mul_zero] at hi
      exact (lt_irrefl _) hi
    rw [rowGap_repeatRows_at_mul p ha hj, dilateExitCoordinate, ite_eq_left (dvd_mul_right a j)]
    simp [Nat.mul_div_cancel_left _ ha]
  · let j := i / a
    let e := i % a
    have hDivmod : i = a * j + e := (Nat.div_add_mod i a).symm
    have hE : 0 < e := Nat.pos_of_ne_zero fun he ↦ hDiv ((Nat.dvd_iff_mod_eq_zero).mpr he)
    have hlt : e < a := Nat.mod_lt _ ha
    rw [dilateExitCoordinate, ite_eq_right hDiv, hDivmod, rowGap_repeatRows_between p hE hlt, Int.cast_zero]

private theorem shape_rays {n : ℕ} {lam mu nu : YoungDiagram} {f : Vertex n → ℝ}
    (hb : boundaryMap f = realBoundary (shapeBoundary n lam mu nu))
    (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) (hnu : nu.colLen 0 ≤ n) (i : ℕ) :
    leftRay f i = (if i = 0 then (nu.rowLen 0 : ℝ) - lam.rowLen 0 else (rowGap lam i : ℝ)) ∧
    rightRay f i = (if i = 0 then (nu.rowLen 0 : ℝ) - mu.rowLen 0 else (rowGap mu i : ℝ)) ∧
    diagonalRay f i = (if i = 0 then 0 else (rowGap nu i : ℝ)) := by
  cases i with
  | zero =>
    simp [leftRay, rightRay, diagonalRay, leftPart_succ_eq_rowLen hb hlam 0,
      rightPart_succ_eq_rowLen hb hmu 0, outputPart_succ_eq_rowLen hb hnu 0]
  | succ i =>
    simp [leftRay, rightRay, diagonalRay, rowGap, leftPart_succ_eq_rowLen hb hlam,
      rightPart_succ_eq_rowLen hb hmu, outputPart_succ_eq_rowLen hb hnu]

/-- Boundary row repetition moves all three families of exits to their
dilated coordinates, including zero-coordinate corner rays. -/
theorem exits_fromLabels_of_repeated_boundary {a n : ℕ} (ha : 0 < a)
    {lam mu nu : YoungDiagram} (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) (hnu : nu.colLen 0 ≤ n)
    {f : Vertex n → ℝ} {g : Vertex (a * n) → ℝ}
    (hf : boundaryMap f = realBoundary (shapeBoundary n lam mu nu))
    (hg : boundaryMap g = realBoundary (shapeBoundary (a * n) (repeatRows a lam) (repeatRows a mu)
      (repeatRows a nu))) :
    (LatticeDensities.fromLabels g).exits =
      (dilateExitCoordinate a (leftRay f), dilateExitCoordinate a (rightRay f),
        dilateExitCoordinate a (diagonalRay f)) := by
  have hl : (repeatRows a lam).colLen 0 ≤ a * n := by
    rw [colLen_repeatRows]
    exact Nat.mul_le_mul_left a hlam
  have hm : (repeatRows a mu).colLen 0 ≤ a * n := by
    rw [colLen_repeatRows]
    exact Nat.mul_le_mul_left a hmu
  have hv : (repeatRows a nu).colLen 0 ≤ a * n := by
    rw [colLen_repeatRows]
    exact Nat.mul_le_mul_left a hnu
  have zeroRow (p : YoungDiagram) : (repeatRows a p).rowLen 0 = p.rowLen 0 := by
    rw [rowLen_repeatRows p ha, Nat.zero_div]
  have move (p : YoungDiagram) (c : ℝ) (e : ℕ → ℝ)
      (hr : ∀ i, e i = if i = 0 then c else (rowGap p i : ℝ)) (i : ℕ) :
      (if i = 0 then c else (rowGap (repeatRows a p) i : ℝ)) = dilateExitCoordinate a e i := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [dilateExitCoordinate, hr]
    · rw [ite_eq_right hi.ne', rowGap_repeatRows p ha hi]
      unfold dilateExitCoordinate
      split_ifs with hDiv
      · have hQuot : 0 < i / a := Nat.div_pos (Nat.le_of_dvd hi hDiv) ha
        rw [hr, ite_eq_right hQuot.ne']
      · rfl
  change (leftRay g, rightRay g, diagonalRay g) = _
  apply Prod.ext
  · funext i
    change leftRay g i = dilateExitCoordinate a (leftRay f) i
    rw [(shape_rays hg hl hm hv i).1, zeroRow nu, zeroRow lam]
    exact move lam _ _ (fun j ↦ (shape_rays hf hlam hmu hnu j).1) i
  · apply Prod.ext
    · funext i
      change rightRay g i = dilateExitCoordinate a (rightRay f) i
      rw [(shape_rays hg hl hm hv i).2.1, zeroRow nu, zeroRow mu]
      exact move mu _ _ (fun j ↦ (shape_rays hf hlam hmu hnu j).2.1) i
    · funext i
      change diagonalRay g i = dilateExitCoordinate a (diagonalRay f) i
      rw [(shape_rays hg hl hm hv i).2.2]
      exact move nu 0 _ (fun j ↦ (shape_rays hf hlam hmu hnu j).2.2) i

/-- Repeating rows preserves and reflects multiplicity one. -/
theorem coefficient_repeatRows_eq_one_iff {a : ℕ} (ha : 0 < a) {lam mu nu : YoungDiagram} :
    coefficient (repeatRows a lam) (repeatRows a mu) (repeatRows a nu) = 1 ↔
      coefficient lam mu nu = 1 := by
  simp only [repeatRows, coefficient_transpose, coefficient_stretch_eq_one_iff ha]

/-- All positive integer refinements of an LR-one boundary have a
unique real hive and a unique normalized lattice measure. -/
theorem existsUnique_latticeMeasure_of_repeated_LR_boundary {a n : ℕ} (ha : 0 < a)
    {lam mu nu : YoungDiagram} (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n)
    (hnu : nu.colLen 0 ≤ n) (hOne : coefficient lam mu nu = 1) :
    ∃ h : Fibre (realBoundary (shapeBoundary (a * n) (repeatRows a lam) (repeatRows a mu) (repeatRows a nu))),
      h.val.val ∈ Cone.positiveHiveLabels (a * n) ∧
      ∃! d : PositiveLatticeMeasure (a * n), d.val.exits = (LatticeDensities.fromLabels h.val.val).exits := by
  have hl : (repeatRows a lam).colLen 0 ≤ a * n := by
    rw [colLen_repeatRows]
    exact Nat.mul_le_mul_left a hlam
  have hm : (repeatRows a mu).colLen 0 ≤ a * n := by
    rw [colLen_repeatRows]
    exact Nat.mul_le_mul_left a hmu
  have hv : (repeatRows a nu).colLen 0 ≤ a * n := by
    rw [colLen_repeatRows]
    exact Nat.mul_le_mul_left a hnu
  have hOne' := (coefficient_repeatRows_eq_one_iff ha).mpr hOne
  have hPos : 0 < coefficient (repeatRows a lam) (repeatRows a mu) (repeatRows a nu) := by
    rw [hOne']
    exact Nat.one_pos
  have hB := (Cone.coefficient_pos_iff_mem_positiveBoundary hl hm hv).mp hPos
  obtain ⟨⟨h⟩, hL, hR⟩ := Cone.mem_positiveBoundary_iff.mp hB
  have hh : h.val.val ∈ Cone.positiveHiveLabels (a * n) := by
    refine Cone.mem_positiveHiveLabels_iff.mpr ⟨h.val.property.1, h.val.rhombusConcave, ?_, ?_⟩
    · change ∀ i, 0 ≤ (boundary h.val).1 i
      rwa [h.property]
    · change ∀ i, 0 ≤ (boundary h.val).2.1 i
      rwa [h.property]
  have hd := (Fulton.subsingleton_exitFibre_iff_coefficient_eq_one hl hm hv h hh).mpr hOne'
  let m := positiveLabelsEquivLatticeMeasures (a * n) ⟨h.val.val, hh⟩
  have hm' : m.val.exits = (LatticeDensities.fromLabels h.val.val).exits := rfl
  refine ⟨h, hh, m, hm', fun d hd' ↦ ?_⟩
  exact congrArg Subtype.val (hd.elim ⟨d, hd'⟩ ⟨m, hm'⟩)

/-- On every integer coordinate refinement, the dilated exit data of an
LR-one hive determine a unique positive balanced lattice measure. -/
theorem existsUnique_latticeMeasure_at_dilated_exits {a n : ℕ} (ha : 0 < a)
    {lam mu nu : YoungDiagram} (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n)
    (hnu : nu.colLen 0 ≤ n) (hOne : coefficient lam mu nu = 1)
    {f : Vertex n → ℝ} (hBoundary : boundaryMap f = realBoundary (shapeBoundary n lam mu nu)) :
    ∃! d : PositiveLatticeMeasure (a * n),
      d.val.exits = (dilateExitCoordinate a (leftRay f), dilateExitCoordinate a (rightRay f),
        dilateExitCoordinate a (diagonalRay f)) := by
  obtain ⟨g, _, hRigidity⟩ :=
    existsUnique_latticeMeasure_of_repeated_LR_boundary ha hlam hmu hnu hOne
  have he := exits_fromLabels_of_repeated_boundary (g := g.val.val) ha hlam hmu hnu hBoundary g.property
  rwa [he] at hRigidity

end QtSelection.LR.Hive.Measure
