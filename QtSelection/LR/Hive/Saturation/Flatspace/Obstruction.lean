import QtSelection.LR.Hive.Saturation.Flatspace

/-!
# Increasable directions in a hexagonal flatspace

The six sides of a lattice hexagon cut out bounds on `j`, `i`, and `i-j`.
When each of its six sides is present, the indicator of the strict interior
has nonnegative slack on every unit rhombus contained in the hexagon. The
geometric obstruction is the loss of a side at a sharp corner.
-/

namespace QtSelection.LR.Hive.Saturation

/-- The six supporting lines of a lattice hexagon. -/
structure HexagonalRegion where
  minJ : ℤ
  maxJ : ℤ
  minI : ℤ
  maxI : ℤ
  minD : ℤ
  maxD : ℤ

namespace HexagonalRegion

/-- All six sides are present, so each corner has an obtuse angle. -/
def IsBlunt (H : HexagonalRegion) : Prop :=
  H.minJ + H.minD < H.minI ∧ H.minI < H.maxJ + H.minD ∧
  H.minI < H.minJ + H.maxD ∧ H.minJ + H.maxD < H.maxI ∧
  H.maxJ + H.minD < H.maxI ∧ H.maxI < H.maxJ + H.maxD

/-- Membership in the closed hexagon. -/
def Closed (H : HexagonalRegion) (j i : ℤ) : Prop :=
  H.minJ ≤ j ∧ j ≤ H.maxJ ∧ H.minI ≤ i ∧ i ≤ H.maxI ∧
  H.minD ≤ i - j ∧ i - j ≤ H.maxD

/-- Membership in the strict interior. -/
def Interior (H : HexagonalRegion) (j i : ℤ) : Prop :=
  H.minJ < j ∧ j < H.maxJ ∧ H.minI < i ∧ i < H.maxI ∧
  H.minD < i - j ∧ i - j < H.maxD

instance (H : HexagonalRegion) (j i : ℤ) : Decidable (H.Interior j i) := by
  unfold Interior
  infer_instance

/-- The indicator of the strict interior, as a candidate hive direction. -/
noncomputable def increment (H : HexagonalRegion) (j i : ℤ) : ℝ :=
  if H.Interior j i then 1 else 0

private theorem increment_diagonal_aux (H : HexagonalRegion) (hH : H.IsBlunt) (j i : ℤ)
    (ha : H.Closed j i) (hb : H.Closed (j + 1) i)
    (hc : H.Closed j (i + 1)) (_hd : H.Closed (j + 1) (i + 1)) :
    0 ≤ H.increment j i + H.increment (j + 1) (i + 1) -
      (H.increment (j + 1) i + H.increment j (i + 1)) := by
  simp only [IsBlunt, Closed] at hH ha hb hc
  simp only [increment, Interior]
  split_ifs with ha' hd' hb' hc' <;> norm_num <;> omega

private theorem increment_vertical_aux (H : HexagonalRegion) (hH : H.IsBlunt) (j i : ℤ)
    (ha : H.Closed j i) (hb : H.Closed (j + 1) i)
    (hc : H.Closed (j + 1) (i + 1)) (hd : H.Closed (j + 2) (i + 1)) :
    0 ≤ H.increment (j + 1) i + H.increment (j + 1) (i + 1) -
      (H.increment j i + H.increment (j + 2) (i + 1)) := by
  simp only [IsBlunt, Closed] at hH ha hb hc hd
  simp only [increment, Interior]
  split_ifs with hb' hc' ha' hd' <;> norm_num <;> omega

private theorem increment_horizontal_aux (H : HexagonalRegion) (hH : H.IsBlunt) (j i : ℤ)
    (ha : H.Closed j i) (hb : H.Closed j (i + 1))
    (hc : H.Closed (j + 1) (i + 1)) (hd : H.Closed (j + 1) (i + 2)) :
    0 ≤ H.increment j (i + 1) + H.increment (j + 1) (i + 1) -
      (H.increment j i + H.increment (j + 1) (i + 2)) := by
  simp only [IsBlunt, Closed] at hH ha hb hc hd
  simp only [increment, Interior]
  split_ifs with hb' hc' ha' hd' <;> norm_num <;> omega

/-- The strict-interior indicator has nonnegative slack on a diagonal
rhombus in the hexagon. -/
theorem increment_diagonal (H : HexagonalRegion) (hH : H.IsBlunt) (j i : ℤ)
    (ha : H.Closed j i) (hb : H.Closed (j + 1) i)
    (hc : H.Closed j (i + 1)) (hd : H.Closed (j + 1) (i + 1)) :
    H.increment (j + 1) i + H.increment j (i + 1) ≤
      H.increment j i + H.increment (j + 1) (i + 1) :=
  sub_nonneg.mp (H.increment_diagonal_aux hH j i ha hb hc hd)

/-- The strict-interior indicator has nonnegative slack on a vertical
rhombus in the hexagon. -/
theorem increment_vertical (H : HexagonalRegion) (hH : H.IsBlunt) (j i : ℤ)
    (ha : H.Closed j i) (hb : H.Closed (j + 1) i)
    (hc : H.Closed (j + 1) (i + 1)) (hd : H.Closed (j + 2) (i + 1)) :
    H.increment j i + H.increment (j + 2) (i + 1) ≤
      H.increment (j + 1) i + H.increment (j + 1) (i + 1) :=
  sub_nonneg.mp (H.increment_vertical_aux hH j i ha hb hc hd)

/-- The strict-interior indicator has nonnegative slack on a horizontal
rhombus in the hexagon. -/
theorem increment_horizontal (H : HexagonalRegion) (hH : H.IsBlunt) (j i : ℤ)
    (ha : H.Closed j i) (hb : H.Closed j (i + 1))
    (hc : H.Closed (j + 1) (i + 1)) (hd : H.Closed (j + 1) (i + 2)) :
    H.increment j i + H.increment (j + 1) (i + 2) ≤
      H.increment j (i + 1) + H.increment (j + 1) (i + 1) :=
  sub_nonneg.mp (H.increment_horizontal_aux hH j i ha hb hc hd)

end HexagonalRegion

variable {n : ℕ}

/-- The first integer coordinate of a vertex in the hive chart. -/
abbrev coordJ (p : Vertex n) : ℤ := (p.val.1.val : ℤ)

/-- The second integer coordinate of a vertex in the hive chart. -/
abbrev coordI (p : Vertex n) : ℤ := (p.val.2.val : ℤ)

namespace HexagonalRegion

/-- The hexagon is contained in the large hive triangle. -/
def InsideTriangle (H : HexagonalRegion) (n : ℕ) : Prop :=
  0 ≤ H.minJ ∧ H.maxI ≤ (n : ℤ) ∧ 0 ≤ H.minD

/-- The grid vertices in the strict interior of this hexagon. -/
def interiorVertices (H : HexagonalRegion) (n : ℕ) : Finset (Vertex n) :=
  Finset.univ.filter fun p ↦ H.Interior (coordJ p) (coordI p)

private theorem interiorVertices_nonempty (H : HexagonalRegion) (hH : H.IsBlunt)
    (hBox : H.InsideTriangle n) : (H.interiorVertices n).Nonempty := by
  let j := (H.minJ + 1).toNat
  let i := (H.minI + 1).toNat
  unfold IsBlunt at hH
  unfold InsideTriangle at hBox
  have hj : (j : ℤ) = H.minJ + 1 := Int.toNat_of_nonneg (by omega)
  have hi : (i : ℤ) = H.minI + 1 := Int.toNat_of_nonneg (by omega)
  refine ⟨Vertex.chart n j i (by omega) (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  change H.Interior (j : ℤ) (i : ℤ)
  rw [hj, hi]
  unfold Interior
  omega

private theorem interior_of_mem_interiorVertices (H : HexagonalRegion) (hBox : H.InsideTriangle n)
    {p : Vertex n} (hp : p ∈ H.interiorVertices n) : IsInterior p := by
  have h := (Finset.mem_filter.mp hp).2
  simp only [Interior, coordJ, coordI] at h
  unfold InsideTriangle at hBox
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hz : p.val.1.val = 0 := congrArg Fin.val h0
    omega
  · change p.val.1.val < p.val.2.val
    omega
  · intro hn
    have hz : p.val.2.val = n := congrArg Fin.val hn
    omega

private theorem indicator_eq_increment (H : HexagonalRegion) (p : Vertex n) :
    vertexIndicator (H.interiorVertices n) p = H.increment (coordJ p) (coordI p) := by
  simp [vertexIndicator, interiorVertices, increment]

end HexagonalRegion

private theorem mem_triangle_up {p : Vertex n} {j i : Fin n} (hji : j ≤ i) :
    p ∈ triangleVertices (.inl ⟨(j, i), hji⟩) ↔
      p = Vertex.chart n j i hji i.isLt.le ∨
      p = Vertex.chart n j (i + 1) (Nat.le_succ_of_le hji) i.isLt ∨
      p = Vertex.chart n (j + 1) (i + 1) (Nat.succ_le_succ hji) i.isLt := by
  change p ∈ ({Vertex.chart n j i hji i.isLt.le,
    Vertex.chart n j (i + 1) (Nat.le_succ_of_le hji) i.isLt,
    Vertex.chart n (j + 1) (i + 1) (Nat.succ_le_succ hji) i.isLt} : Finset (Vertex n)) ↔ _
  simp only [Finset.mem_insert, Finset.mem_singleton]

private theorem mem_triangle_down {p : Vertex n} {j i : Fin n} (hji : j < i) :
    p ∈ triangleVertices (.inr ⟨(j, i), hji⟩) ↔
      p = Vertex.chart n j i hji.le i.isLt.le ∨
      p = Vertex.chart n (j + 1) i hji i.isLt.le ∨
      p = Vertex.chart n (j + 1) (i + 1) (Nat.succ_le_succ hji.le) i.isLt := by
  change p ∈ ({Vertex.chart n j i hji.le i.isLt.le, Vertex.chart n (j + 1) i hji i.isLt.le,
    Vertex.chart n (j + 1) (i + 1) (Nat.succ_le_succ hji.le) i.isLt} : Finset (Vertex n)) ↔ _
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- Every vertex of a unit triangle incident to a strict interior point of
the hexagon still belongs to the closed hexagon. -/
theorem HexagonalRegion.closed_of_mem_triangle_of_interior (H : HexagonalRegion)
    {t : UnitTriangle n} {p q : Vertex n} (hp : p ∈ triangleVertices t)
    (hq : q ∈ triangleVertices t) (hpi : H.Interior (coordJ p) (coordI p)) :
    H.Closed (coordJ q) (coordI q) := by
  rcases t with ⟨⟨j,i⟩,hji⟩ | ⟨⟨j,i⟩,hji⟩
  · rw [mem_triangle_up hji] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      simp only [HexagonalRegion.Interior, HexagonalRegion.Closed, coordJ, coordI, Vertex.chart, Nat.cast_add,
        Nat.cast_one] at hpi ⊢ <;> omega
  · rw [mem_triangle_down hji] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      simp only [HexagonalRegion.Interior, HexagonalRegion.Closed, coordJ, coordI, Vertex.chart, Nat.cast_add,
        Nat.cast_one] at hpi ⊢ <;> omega

private structure RhombusCorners (n : ℕ) where
  obtuseFirst : Vertex n
  obtuseLast : Vertex n
  acuteFirst : Vertex n
  acuteLast : Vertex n

private def rhombusCorners : RhombusIndex n → RhombusCorners n
  | .inl ⟨⟨j, i⟩, h⟩ =>
    ⟨Vertex.chart n j i h.le i.isLt.le, Vertex.chart n (j + 1) (i + 1) (Nat.succ_le_succ h.le) i.isLt,
      Vertex.chart n (j + 1) i h i.isLt.le, Vertex.chart n j (i + 1) (Nat.le_succ_of_le h.le) i.isLt⟩
  | .inr (.inl ⟨⟨j, i⟩, h⟩) => by
    have hji : (j : ℕ) < (i : ℕ) := h
    exact ⟨Vertex.chart n (j + 1) i (by omega) i.isLt.le,
      Vertex.chart n (j + 1) (i + 1) (by omega) i.isLt,
      Vertex.chart n j i (by omega) i.isLt.le, Vertex.chart n (j + 2) (i + 1) (by omega) i.isLt⟩
  | .inr (.inr ⟨⟨⟨j, i⟩, h⟩, hi⟩) => by
    have hji : (j : ℕ) ≤ (i : ℕ) := h
    have hin : (i : ℕ) + 2 ≤ n := hi
    exact ⟨Vertex.chart n j (i + 1) (by omega) (by omega),
      Vertex.chart n (j + 1) (i + 1) (by omega) (by omega),
      Vertex.chart n j i hji (by omega), Vertex.chart n (j + 1) (i + 2) (by omega) hin⟩

private theorem slack_eq_corners (r : RhombusIndex n) (f : Vertex n → ℝ) :
    rhombusSlack r f =
      f (rhombusCorners r).obtuseFirst + f (rhombusCorners r).obtuseLast -
        (f (rhombusCorners r).acuteFirst + f (rhombusCorners r).acuteLast) := by
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hin⟩)) <;> rfl

private def rhombusVertices (r : RhombusIndex n) : Finset (Vertex n) :=
  let c := rhombusCorners r
  {c.obtuseFirst, c.obtuseLast, c.acuteFirst, c.acuteLast}

private theorem rhombusVertices_eq_union (r : RhombusIndex n) :
    rhombusVertices r = triangleVertices (rhombusTriangles r).1 ∪ triangleVertices (rhombusTriangles r).2 := by
  ext p
  rw [Finset.mem_union]
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hin⟩))
  all_goals
    simp only [rhombusVertices, rhombusCorners, rhombusTriangles, id_eq, mem_triangle_up, mem_triangle_down,
      Finset.mem_insert, Finset.mem_singleton]
    tauto

private theorem increment_slack_nonneg_of_closed (H : HexagonalRegion) (hH : H.IsBlunt)
    (r : RhombusIndex n) (hr : ∀ p ∈ rhombusVertices r, H.Closed (coordJ p) (coordI p)) :
    0 ≤ rhombusSlack r (vertexIndicator (H.interiorVertices n)) := by
  let c := rhombusCorners r
  have ha := hr c.obtuseFirst (by simp [rhombusVertices, c])
  have hb := hr c.obtuseLast (by simp [rhombusVertices, c])
  have hc := hr c.acuteFirst (by simp [rhombusVertices, c])
  have hd := hr c.acuteLast (by simp [rhombusVertices, c])
  rw [slack_eq_corners, HexagonalRegion.indicator_eq_increment, HexagonalRegion.indicator_eq_increment,
    HexagonalRegion.indicator_eq_increment, HexagonalRegion.indicator_eq_increment]
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hin⟩))
  · simp only [c, rhombusCorners, coordJ, coordI, Vertex.chart, Nat.cast_add, Nat.cast_one] at ha hb hc hd ⊢
    exact sub_nonneg.mpr (H.increment_diagonal hH j.val i.val ha hc hd hb)
  · simp only [c, rhombusCorners, coordJ, coordI, Vertex.chart, Nat.cast_add, Nat.cast_one] at ha hb hc hd ⊢
    exact sub_nonneg.mpr (H.increment_vertical hH j.val i.val hc ha hb hd)
  · simp only [c, rhombusCorners, coordJ, coordI, Vertex.chart, Nat.cast_add, Nat.cast_one] at ha hb hc hd ⊢
    exact sub_nonneg.mpr (H.increment_horizontal hH j.val i.val hc ha hb hd)

/-- When the triangles of a proper hexagon are closed under crossing tight
rhombi, its strict interior is an increasable set. -/
theorem increasable_of_hexagonal_region (h : Hive n ℝ) (H : HexagonalRegion)
    (hH : H.IsBlunt) (hBox : H.InsideTriangle n) (Q : UnitTriangle n → Prop)
    (hFlat : ∀ t, Q t ↔ ∀ p ∈ triangleVertices t, H.Closed (coordJ p) (coordI p))
    (hAdjacent : ∀ r : RhombusIndex n, rhombusSlack r h.val = 0 →
      (Q (rhombusTriangles r).1 ↔ Q (rhombusTriangles r).2)) :
    Increasable h (H.interiorVertices n) := by
  apply (increasable_iff_tight_rhombi h _).mpr
  refine ⟨H.interiorVertices_nonempty hH hBox, fun _ hp ↦ H.interior_of_mem_interiorVertices hBox hp, ?_⟩
  intro r hr
  by_cases hi : ∃ p ∈ rhombusVertices r, H.Interior (coordJ p) (coordI p)
  · obtain ⟨p, hp, hpi⟩ := hi
    rw [rhombusVertices_eq_union, Finset.mem_union] at hp
    have hPair : Q (rhombusTriangles r).1 ∧ Q (rhombusTriangles r).2 := by
      rcases hp with hp | hp
      · have hf := (hFlat _).mpr fun _ hq ↦ H.closed_of_mem_triangle_of_interior hp hq hpi
        exact ⟨hf, (hAdjacent r hr).mp hf⟩
      · have hf := (hFlat _).mpr fun _ hq ↦ H.closed_of_mem_triangle_of_interior hp hq hpi
        exact ⟨(hAdjacent r hr).mpr hf, hf⟩
    apply increment_slack_nonneg_of_closed H hH r
    intro q hq
    rw [rhombusVertices_eq_union, Finset.mem_union] at hq
    exact hq.elim ((hFlat _).mp hPair.1 q) ((hFlat _).mp hPair.2 q)
  · have hz (p : Vertex n) (hp : p ∈ rhombusVertices r) :
        vertexIndicator (H.interiorVertices n) p = 0 := by
      rw [HexagonalRegion.indicator_eq_increment, HexagonalRegion.increment,
        ite_eq_right (fun hh ↦ hi ⟨p, hp, hh⟩)]
    rw [slack_eq_corners, hz _ (by simp [rhombusVertices]), hz _ (by simp [rhombusVertices]),
      hz _ (by simp [rhombusVertices]), hz _ (by simp [rhombusVertices])]
    simp

end QtSelection.LR.Hive.Saturation
