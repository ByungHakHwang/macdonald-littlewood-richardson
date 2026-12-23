import QtSelection.LR.Hive.Saturation.Flatspace.ContactSlabs
import QtSelection.LR.Hive.Saturation.Flatspace.ExposureGeometry

/-!
# Relative interiors of exposed sides

A point on exactly one supporting line lies strictly between the two
corners of that side. Strict lattice interior points lie in the real
interior of the corresponding contact region.
-/

namespace QtSelection.LR.Hive.Saturation

/-- View a pair of integer coordinates as a real point. -/
def intPoint (p : ℤ × ℤ) : ℝ × ℝ := (p.1, p.2)

@[simp] theorem intPoint_coordVertex {n : ℕ} (p : Vertex n) :
    intPoint (coordJ p, coordI p) = vertexPoint p := by
  simp only [intPoint, vertexPoint, coordJ, coordI, Int.cast_natCast]

theorem intPoint_injective : Function.Injective intPoint := by
  intro p q he
  apply Prod.ext
  · exact Int.cast_injective (congrArg Prod.fst he)
  · exact Int.cast_injective (congrArg Prod.snd he)

private theorem exists_strict_combo_of_progress {p q x direction : ℝ × ℝ} {w m : ℝ}
    (hm : 0 < m) (hmw : m < w)
    (hq : q = p + w • direction) (hx : x = p + m • direction) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ r + s = 1 ∧ r • p + s • q = x := by
  have hw : 0 < w := hm.trans hmw
  let s := m / w
  let r := 1 - s
  have hS : 0 < s := div_pos hm hw
  have hR : 0 < r := sub_pos.mpr ((div_lt_one hw).mpr hmw)
  have hrs : r + s = 1 := sub_add_cancel 1 s
  have hsw : s * w = m := div_mul_cancel₀ _ hw.ne'
  refine ⟨r, s, hR, hS, hrs, ?_⟩
  rw [hq, hx, smul_add, smul_smul, ← add_assoc, ← add_smul, hrs, one_smul, hsw]

private theorem lower_bound_combo {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r + s = 1)
    {m a b z : ℤ} (ha : m ≤ a) (hb : m ≤ b)
    (he : r * (a : ℝ) + s * (b : ℝ) = (z : ℝ)) :
    m ≤ z ∧ (z = m ↔ a = m ∧ b = m) := by
  have hl : (m : ℝ) = r * (m : ℝ) + s * (m : ℝ) := by rw [← add_mul, hrs, one_mul]
  have hma : (m : ℝ) ≤ (a : ℝ) := Int.cast_le.mpr ha
  have hmb : (m : ℝ) ≤ (b : ℝ) := Int.cast_le.mpr hb
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hma hr.le)
    (mul_le_mul_of_nonneg_left hmb hs.le)
  refine ⟨Int.cast_le.mp (hl.trans_le (hsum.trans_eq he)), ?_⟩
  constructor
  · intro hz
    have heq : r * (a : ℝ) + s * (b : ℝ) = (m : ℝ) := by simpa only [hz] using he
    refine ⟨le_antisymm (le_of_not_gt fun h => ?_) ha, le_antisymm (le_of_not_gt fun h => ?_) hb⟩
    · have hlt := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (Int.cast_lt.mpr h) hr)
        (mul_le_mul_of_nonneg_left hmb hs.le)
      exact (hl.trans_lt (hlt.trans_eq heq)).false
    · have hlt := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hma hr.le)
        (mul_lt_mul_of_pos_left (Int.cast_lt.mpr h) hs)
      exact (hl.trans_lt (hlt.trans_eq heq)).false
  · rintro ⟨rfl, rfl⟩
    exact Int.cast_injective (he.symm.trans hl.symm)

private theorem bounds_combo {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r + s = 1)
    {m M a b z : ℤ} (ha : m ≤ a ∧ a ≤ M) (hb : m ≤ b ∧ b ≤ M)
    (he : r * (a : ℝ) + s * (b : ℝ) = (z : ℝ)) :
    (m ≤ z ∧ z ≤ M) ∧ (z = m ↔ a = m ∧ b = m) ∧ (z = M ↔ a = M ∧ b = M) := by
  have hl := lower_bound_combo hr hs hrs ha.1 hb.1 he
  have hu := lower_bound_combo hr hs hrs (neg_le_neg ha.2) (neg_le_neg hb.2)
    (show r * ((-a : ℤ) : ℝ) + s * ((-b : ℤ) : ℝ) = ((-z : ℤ) : ℝ) by
      push_cast
      linear_combination -he)
  exact ⟨⟨hl.1, neg_le_neg_iff.mp hu.1⟩, hl.2, by simpa only [neg_inj] using hu.2⟩

private theorem intPoint_coord_combo {p q : ℤ × ℤ} {j i : ℤ} {r s : ℝ}
    (he : r • intPoint p + s • intPoint q = intPoint (j, i)) :
    r * (p.1 : ℝ) + s * (q.1 : ℝ) = (j : ℝ) ∧
      r * (p.2 : ℝ) + s * (q.2 : ℝ) = (i : ℝ) ∧
      r * ((p.2 - p.1 : ℤ) : ℝ) + s * ((q.2 - q.1 : ℤ) : ℝ) = ((i - j : ℤ) : ℝ) := by
  have hJ : r * (p.1 : ℝ) + s * (q.1 : ℝ) = (j : ℝ) := congrArg Prod.fst he
  have hI : r * (p.2 : ℝ) + s * (q.2 : ℝ) = (i : ℝ) := congrArg Prod.snd he
  refine ⟨hJ, hI, ?_⟩
  push_cast
  linear_combination hI - hJ

namespace HexagonalRegion

@[simp] theorem realClosed_intPoint (H : HexagonalRegion) (j i : ℤ) :
    H.realClosed (intPoint (j, i)) ↔ H.Closed j i := by
  simp only [realClosed, intPoint, Closed, ← Int.cast_sub, Int.cast_le]

theorem realClosed_intPoint_corners {H : HexagonalRegion} (ht : H.TightBounds) (k : Fin 6) :
    H.realClosed (intPoint (H.corners k)) := by
  rw [show H.corners k = ((H.corners k).1, (H.corners k).2) from rfl, realClosed_intPoint]
  exact H.corners_closed ht k

theorem intPoint_corners_ne_next_of_sideLength_pos {H : HexagonalRegion} (ht : H.TightBounds)
    {k : Fin 6} (hk : 0 < H.sideLengths k) :
    intPoint (H.corners k) ≠ intPoint (H.corners (k + 1)) := by
  intro he
  have hJ := congrArg Prod.fst (intPoint_injective he)
  have hI := congrArg Prod.snd (intPoint_injective he)
  have hLength := H.sideLengths_cast ht k
  suffices H.sideLengthInt k = 0 by omega
  fin_cases k <;> norm_num [corners, sideLengthInt, Fin.add_def] at hJ hI ⊢ <;> omega

private theorem prev_ne (k : Fin 6) : k - 1 ≠ k := by fin_cases k <;> decide

private theorem next_ne (k : Fin 6) : k + 1 ≠ k := by fin_cases k <;> decide

/-- A point on just one support line is strictly between the two corners
of that positive-length side. -/
theorem StrictSidePoint.two_le_length_and_exists_convexCombo {H : HexagonalRegion}
    (ht : H.TightBounds) {k : Fin 6} {j i : ℤ} (hp : H.StrictSidePoint k j i) :
    2 ≤ H.sideLengths k ∧ ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ r + s = 1 ∧
      r • intPoint (H.corners k) + s • intPoint (H.corners (k + 1)) = intPoint (j, i) := by
  let offsets : Fin 6 → ℤ := ![j - H.minJ, j - (H.minI - H.minD), i - (H.maxJ + H.minD),
    H.maxJ - j, H.maxI - H.maxD - j, H.minJ + H.maxD - i]
  let directions : Fin 6 → ℤ × ℤ := ![(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]
  have hClosed := hp.1
  have hOn := hp.2.1
  have hPrev := hp.2.2 (k - 1) (prev_ne k)
  have hNext := hp.2.2 (k + 1) (next_ne k)
  have hBounds : 0 < offsets k ∧ offsets k < H.sideLengthInt k := by
    fin_cases k <;>
      norm_num [offsets, OnSide, sideLengthInt, Closed, Fin.add_def, Fin.sub_def]
        at hClosed hOn hPrev hNext ⊢ <;> omega
  have hQ : intPoint (H.corners (k + 1)) = intPoint (H.corners k) +
      (H.sideLengthInt k : ℝ) • intPoint (directions k) := by
    fin_cases k <;> apply Prod.ext <;>
      norm_num [intPoint, corners, directions, sideLengthInt, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Fin.add_def] <;> ring
  have hX : intPoint (j, i) = intPoint (H.corners k) +
      (offsets k : ℝ) • intPoint (directions k) := by
    have hJ : j = (H.corners k).1 + offsets k * (directions k).1 := by
      fin_cases k <;> norm_num [OnSide, corners, offsets, directions] at hOn ⊢ <;> omega
    have hI : i = (H.corners k).2 + offsets k * (directions k).2 := by
      fin_cases k <;> norm_num [OnSide, corners, offsets, directions] at hOn ⊢ <;> omega
    apply Prod.ext
    · simp only [intPoint, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      exact_mod_cast hJ
    · simp only [intPoint, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      exact_mod_cast hI
  have hSide' := H.sideLengths_cast ht k
  exact ⟨by omega,
    exists_strict_combo_of_progress (Int.cast_pos.mpr hBounds.1) (Int.cast_lt.mpr hBounds.2) hQ hX⟩

theorem StrictSidePoint.pos_length_and_exists_convexCombo {H : HexagonalRegion}
    (ht : H.TightBounds) {k : Fin 6} {j i : ℤ} (hp : H.StrictSidePoint k j i) :
    0 < H.sideLengths k ∧ ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ r + s = 1 ∧
      r • intPoint (H.corners k) + s • intPoint (H.corners (k + 1)) = intPoint (j, i) := by
  obtain ⟨hLen, hCombo⟩ := hp.two_le_length_and_exists_convexCombo ht
  exact ⟨by omega, hCombo⟩

private theorem eq_of_two_common_supports {H : HexagonalRegion}
    (hWidths : H.minJ < H.maxJ ∧ H.minI < H.maxI ∧ H.minD < H.maxD)
    {k l : Fin 6} (hkl : l ≠ k) {a b : ℤ × ℤ}
    (hak : H.OnSide k a.1 a.2) (hbk : H.OnSide k b.1 b.2)
    (hal : H.OnSide l a.1 a.2) (hbl : H.OnSide l b.1 b.2) : a = b := by
  apply Prod.ext <;> fin_cases k <;> fin_cases l <;>
    norm_num [OnSide] at hak hbk hal hbl hkl <;> omega

private theorem strictSidePoint_of_convexCombo_corners_of_ne {H : HexagonalRegion}
    (ht : H.TightBounds) (hWidths : H.minJ < H.maxJ ∧ H.minI < H.maxI ∧ H.minD < H.maxD)
    {k : Fin 6} (hk : H.corners k ≠ H.corners (k + 1)) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : r + s = 1) {j i : ℤ}
    (he : r • intPoint (H.corners k) + s • intPoint (H.corners (k + 1)) = intPoint (j, i)) :
    H.StrictSidePoint k j i := by
  let a := H.corners k
  let b := H.corners (k + 1)
  obtain ⟨hJAt, hIAt, hDAt⟩ := intPoint_coord_combo he
  obtain ⟨haj₀, haj₁, hai₀, hai₁, had₀, had₁⟩ := H.corners_closed ht k
  obtain ⟨hbj₀, hbj₁, hbi₀, hbi₁, hbd₀, hbd₁⟩ := H.corners_closed ht (k + 1)
  have hJ := bounds_combo hr hs hrs ⟨haj₀, haj₁⟩ ⟨hbj₀, hbj₁⟩ hJAt
  have hI := bounds_combo hr hs hrs ⟨hai₀, hai₁⟩ ⟨hbi₀, hbi₁⟩ hIAt
  have hD := bounds_combo hr hs hrs ⟨had₀, had₁⟩ ⟨hbd₀, hbd₁⟩ hDAt
  have hEquiv (l : Fin 6) : H.OnSide l j i ↔ H.OnSide l a.1 a.2 ∧ H.OnSide l b.1 b.2 := by
    fin_cases l
    · exact hI.2.1
    · exact hD.2.1
    · exact hJ.2.2
    · exact hI.2.2
    · exact hD.2.2
    · exact hJ.2.1
  have hEndpoints : H.OnSide k a.1 a.2 ∧ H.OnSide k b.1 b.2 := by
    fin_cases k <;> norm_num [OnSide, a, b, corners, Fin.add_def]
  refine ⟨⟨hJ.1.1, hJ.1.2, hI.1.1, hI.1.2, hD.1.1, hD.1.2⟩, (hEquiv k).mpr hEndpoints, ?_⟩
  intro l hkl hL
  obtain ⟨hal, hbl⟩ := (hEquiv l).mp hL
  exact hk (eq_of_two_common_supports hWidths hkl hEndpoints.1 hEndpoints.2 hal hbl)

/-- A point in the relative interior of a side remains in the relative
interior on the other polygon when the two endpoints are exchanged. -/
theorem StrictSidePoint.transfer_of_reversed_corners {H K : HexagonalRegion} {k l : Fin 6}
    {j i : ℤ} (hp : H.StrictSidePoint k j i) (hH : H.TightBounds) (hK : K.TightBounds)
    (hWidths : K.minJ < K.maxJ ∧ K.minI < K.maxI ∧ K.minD < K.maxD)
    (ha : K.corners l = H.corners (k + 1)) (hb : K.corners (l + 1) = H.corners k) :
    K.StrictSidePoint l j i := by
  obtain ⟨hk, r, s, hr, hs, hrs, he⟩ := hp.pos_length_and_exists_convexCombo hH
  have hne : K.corners l ≠ K.corners (l + 1) := by
    rw [ha, hb]
    exact fun h => H.intPoint_corners_ne_next_of_sideLength_pos hH hk (congrArg intPoint h.symm)
  apply strictSidePoint_of_convexCombo_corners_of_ne hK hWidths hne hs hr
    ((add_comm s r).trans hrs)
  rw [ha, hb, add_comm]
  exact he

end HexagonalRegion

/-- Strict lattice inequalities give an open real neighborhood in a contact
region described by the six weak inequalities. -/
theorem vertexPoint_mem_interior_contactRegion_of_hexagonalInterior {n : ℕ}
    {f : Vertex n → ℝ} {t : UnitTriangle n} {H : HexagonalRegion} {p : Vertex n}
    (hRegion : ∀ x : ℝ × ℝ, x ∈ contactRegion f (triangleAffine f t) ↔ H.realClosed x)
    (hp : H.Interior (coordJ p) (coordI p)) :
    vertexPoint p ∈ interior (contactRegion f (triangleAffine f t)) := by
  let U : Set (ℝ × ℝ) := {x | (H.minJ : ℝ) < x.1 ∧ x.1 < (H.maxJ : ℝ) ∧
    (H.minI : ℝ) < x.2 ∧ x.2 < (H.maxI : ℝ) ∧
    (H.minD : ℝ) < x.2 - x.1 ∧ x.2 - x.1 < (H.maxD : ℝ)}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          ((isOpen_lt continuous_snd continuous_const).inter
            ((isOpen_lt continuous_const (continuous_snd.sub continuous_fst)).inter
              (isOpen_lt (continuous_snd.sub continuous_fst) continuous_const)))))
  have hSub : U ⊆ contactRegion f (triangleAffine f t) := by
    rintro x ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact (hRegion x).mpr ⟨h₁.le, h₂.le, h₃.le, h₄.le, h₅.le, h₆.le⟩
  apply (interior_maximal hSub hU)
  change (H.minJ : ℝ) < (p.val.1.val : ℝ) ∧ (p.val.1.val : ℝ) < (H.maxJ : ℝ) ∧
    (H.minI : ℝ) < (p.val.2.val : ℝ) ∧ (p.val.2.val : ℝ) < (H.maxI : ℝ) ∧
    (H.minD : ℝ) < (p.val.2.val : ℝ) - (p.val.1.val : ℝ) ∧
      (p.val.2.val : ℝ) - (p.val.1.val : ℝ) < (H.maxD : ℝ)
  simp only [HexagonalRegion.Interior] at hp
  exact_mod_cast hp

end QtSelection.LR.Hive.Saturation
