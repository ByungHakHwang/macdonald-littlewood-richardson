import QtSelection.LR.Hive.Fulton.EdgeAssignment
import QtSelection.LR.Hive.Fulton.NearTight

/-!
# Discrete separation by primal edges in the hive triangle

A signed assignment to primal edges with zero divergence about each
interior vertex integrates to a potential on the dual unit triangles.
A dual path using only zero assigned edges must stay at the same
potential. In the shortest-cycle proof of multiplicity one this gives
the separation required when bad short diagonals form a primal cycle.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation

variable {R : Type*} [AddCommGroup R] {n : ℕ}

/-- Equality of incoming and outgoing assignments at the interior vertex
with chart coordinates `(j+1,i+1)`. The horizontal field uses the opposite
sign to the increasing primal edge orientation. -/
def DualClosed (e : GridIncrements R) (n : ℕ) : Prop :=
  ∀ j i, j < i → i + 2 ≤ n →
    e.vertical (j + 1) (i + 1) + e.diagonal (j + 1) (i + 1) =
      e.diagonal j i + e.vertical (j + 1) i + e.horizontal (j + 1) (i + 1) - e.horizontal j (i + 1)

private def dualUpAt (e : GridIncrements R) (j i : ℕ) : R :=
  (∑ k ∈ Finset.range i, (e.horizontal 0 (k + 1) - e.diagonal 0 (k + 1))) +
    ∑ k ∈ Finset.range j, (e.diagonal k i + e.vertical (k + 1) i)

private def dualDownAt (e : GridIncrements R) (j i : ℕ) : R :=
  dualUpAt e j i + e.diagonal j i

private theorem dualUpAt_succ (e : GridIncrements R) (j i : ℕ) :
    dualUpAt e (j + 1) i - dualUpAt e j i = e.diagonal j i + e.vertical (j + 1) i := by
  unfold dualUpAt
  rw [Finset.sum_range_succ]
  abel

private theorem dualDownAt_succ (e : GridIncrements R) (j i : ℕ) :
    dualDownAt e (j + 1) i - dualDownAt e j i = e.vertical (j + 1) i + e.diagonal (j + 1) i := by
  unfold dualDownAt
  have h := dualUpAt_succ e j i
  calc
    _ = (dualUpAt e (j + 1) i - dualUpAt e j i) + (e.diagonal (j + 1) i - e.diagonal j i) := by abel
    _ = _ := by rw [h]; abel

private theorem dualDownAt_succ_row (e : GridIncrements R) (he : DualClosed e n) {j i : ℕ}
    (hj : j ≤ i) (hi : i + 2 ≤ n) :
    dualDownAt e j (i + 1) - dualUpAt e j i = e.horizontal j (i + 1) := by
  induction j with
  | zero =>
    simp only [dualDownAt, dualUpAt, Finset.sum_range_succ _ i, Finset.range_zero, Finset.sum_empty, add_zero]
    abel
  | succ j ih =>
    have h := ih (by omega : j ≤ i)
    have hBal := he j i (by omega) hi
    calc
      _ = (dualDownAt e j (i + 1) - dualUpAt e j i) +
          ((dualDownAt e (j + 1) (i + 1) - dualDownAt e j (i + 1)) -
            (dualUpAt e (j + 1) i - dualUpAt e j i)) := by abel
      _ = _ := by
        rw [h, dualDownAt_succ, dualUpAt_succ, hBal]
        abel

/-- A potential on the unit triangles, using the leftmost triangle of each
row as its starting point. -/
def dualPotential (e : GridIncrements R) : UnitTriangle n → R
  | .inl t => dualUpAt e t.val.1 t.val.2
  | .inr t => dualDownAt e t.val.1 t.val.2

/-- The desired change when crossing the short edge of a rhombus from its
up triangle to its down triangle. -/
def dualCrossing (e : GridIncrements R) : RhombusIndex n → R
  | .inl ⟨⟨j, i⟩, _⟩ => e.diagonal j i
  | .inr (.inl ⟨⟨j, i⟩, _⟩) => -e.vertical (j + 1) i
  | .inr (.inr ⟨⟨⟨j, i⟩, _⟩, _⟩) => e.horizontal j (i + 1)

/-- The dual primitive has the prescribed jump across every interior edge. -/
theorem dualPotential_sub_of_rhombus (e : GridIncrements R) (he : DualClosed e n) (r : RhombusIndex n) :
    dualPotential e (rhombusTriangles r).2 - dualPotential e (rhombusTriangles r).1 = dualCrossing e r := by
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hin⟩))
  · change dualUpAt e j i + e.diagonal j i - dualUpAt e j i = e.diagonal j i
    abel
  · change dualUpAt e j i + e.diagonal j i - dualUpAt e (j + 1) i = -e.vertical (j + 1) i
    calc
      _ = e.diagonal j i - (dualUpAt e (j + 1) i - dualUpAt e j i) := by abel
      _ = _ := by rw [dualUpAt_succ]; abel
  · change dualDownAt e j (i + 1) - dualUpAt e j i = e.horizontal j (i + 1)
    exact dualDownAt_succ_row e he hji hin

/-- Adjacency on the triangle dual restricted to a chosen set of
rhombi whose diagonals are traversable. -/
def DualAdjacent (A : RhombusIndex n → Prop) (u v : UnitTriangle n) : Prop :=
  ∃ r, A r ∧
    ((rhombusTriangles r).1 = u ∧ (rhombusTriangles r).2 = v ∨
     (rhombusTriangles r).2 = u ∧ (rhombusTriangles r).1 = v)

theorem dualPotential_eq_of_reaches (e : GridIncrements R) (he : DualClosed e n)
    {A : RhombusIndex n → Prop} (hZero : ∀ r, A r → dualCrossing e r = 0)
    {u v : UnitTriangle n} (hPath : Relation.ReflTransGen (DualAdjacent A) u v) :
    dualPotential e u = dualPotential e v := by
  induction hPath with
  | refl => rfl
  | tail _ hAdj hEq =>
    rcases hAdj with ⟨r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hEq.trans (sub_eq_zero.mp ((dualPotential_sub_of_rhombus e he r).trans (hZero r hr))).symm
    · exact hEq.trans (sub_eq_zero.mp ((dualPotential_sub_of_rhombus e he r).trans (hZero r hr)))

/-- A path in the triangle dual using only edges with vanishing jump
cannot connect the two sides of a nonzero jump. -/
theorem not_dualReaches_across_nonzero (e : GridIncrements R) (he : DualClosed e n)
    {A : RhombusIndex n → Prop} (hZero : ∀ r, A r → dualCrossing e r = 0)
    (r : RhombusIndex n) (hne : dualCrossing e r ≠ 0) :
    ¬ Relation.ReflTransGen (DualAdjacent A) (rhombusTriangles r).1 (rhombusTriangles r).2 := by
  intro hPath
  have hEq := dualPotential_eq_of_reaches e he hZero hPath
  exact hne ((dualPotential_sub_of_rhombus e he r).symm.trans (sub_eq_zero.mpr hEq.symm))

private abbrev col (p : Vertex n) : ℕ := p.val.1.val
private abbrev row (p : Vertex n) : ℕ := p.val.2.val

private def forwardNeighbor (p q : Vertex n) : Prop :=
  (col q = col p + 1 ∧ row q = row p) ∨
  (col q = col p + 1 ∧ row q = row p + 1) ∨
  (col q = col p ∧ row q = row p + 1)

private theorem forward_sharedVertices (r : RhombusIndex n) :
    forwardNeighbor (rhombusSharedVertices r).1 (rhombusSharedVertices r).2 := by
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hin⟩))
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inl ⟨rfl, rfl⟩

/-- The graph of the short diagonals of the chosen rhombi. -/
def shortEdgeGraph (B : RhombusIndex n → Prop) : SimpleGraph (Vertex n) where
  Adj p q := ∃ r, B r ∧
    ((rhombusSharedVertices r).1 = p ∧ (rhombusSharedVertices r).2 = q ∨
     (rhombusSharedVertices r).2 = p ∧ (rhombusSharedVertices r).1 = q)
  symm := ⟨by
    rintro p q ⟨r, hr, ⟨hp, hq⟩ | ⟨hp, hq⟩⟩
    · exact ⟨r, hr, Or.inr ⟨hq, hp⟩⟩
    · exact ⟨r, hr, Or.inl ⟨hq, hp⟩⟩⟩
  loopless := ⟨by
    rintro p ⟨r, _, ⟨hp, hq⟩ | ⟨hp, hq⟩⟩ <;>
      have h := forward_sharedVertices r <;> rw [hp, hq] at h <;>
      rcases h with h | h | h <;> omega⟩

private theorem exists_rim_of_adj {B : RhombusIndex n → Prop} (H : UnitHexagon n) {q : Vertex n}
    (hq : (shortEdgeGraph B).Adj H.center q) : ∃ k, H.rim k = q := by
  have hEq (p : Vertex n) (hcol : col p = col q) (hrow : row p = row q) : p = q :=
    Subtype.ext (Prod.ext (Fin.ext hcol) (Fin.ext hrow))
  obtain ⟨r, _, ⟨hp, hq⟩ | ⟨hp, hq⟩⟩ := hq
  · have h := forward_sharedVertices r
    rw [hp, hq] at h
    rcases h with ⟨hcol, hrow⟩ | ⟨hcol, hrow⟩ | ⟨hcol, hrow⟩
    · exact ⟨0, hEq _ hcol.symm hrow.symm⟩
    · exact ⟨1, hEq _ hcol.symm hrow.symm⟩
    · exact ⟨2, hEq _ hcol.symm hrow.symm⟩
  · have h := forward_sharedVertices r
    rw [hp, hq] at h
    rcases h with ⟨hcol, hrow⟩ | ⟨hcol, hrow⟩ | ⟨hcol, hrow⟩
    · refine ⟨3, hEq _ ?_ hrow⟩
      change H.j + 1 = col q + 1 at hcol
      change H.j = col q
      omega
    · refine ⟨4, hEq _ ?_ ?_⟩
      · change H.j + 1 = col q + 1 at hcol
        change H.j = col q
        omega
      · change H.i + 1 = row q + 1 at hrow
        change H.i = row q
        omega
    · refine ⟨5, hEq _ hcol ?_⟩
      change H.i + 1 = row q + 1 at hrow
      change H.i = row q
      omega

theorem UnitHexagon.rim_injective (H : UnitHexagon n) : Function.Injective H.rim := by
  intro k l h
  have hCol := congrArg col h
  have hRow := congrArg row h
  fin_cases k <;> fin_cases l <;> first
  | rfl
  | simp [UnitHexagon.rim, Vertex.chart, col, row] at hCol hRow

private theorem sum_rim_eq_zero {B : RhombusIndex n → Prop} (F : Vertex n → Vertex n → R)
    (hSupport : ∀ p q, ¬ (shortEdgeGraph B).Adj p q → F p q = 0)
    (hBalance : ∀ p, ∑ q : Vertex n, F p q = 0) (H : UnitHexagon n) :
    ∑ k : Fin 6, F H.center (H.rim k) = 0 := by
  classical
  rw [← Finset.sum_image (f := F H.center) (s := Finset.univ) H.rim_injective.injOn,
      ← hBalance H.center]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro q _ hq
  apply hSupport
  intro hAdj
  obtain ⟨k, hk⟩ := exists_rim_of_adj H hAdj
  exact hq (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)

private def primalIncrements (F : Vertex n → Vertex n → R) : GridIncrements R where
  vertical j i := if h : j ≤ i ∧ i < n then
    F (Vertex.chart n j i h.1 h.2.le) (Vertex.chart n j (i + 1) (by omega) h.2) else 0
  horizontal j i := if h : j < i ∧ i ≤ n then
    -F (Vertex.chart n j i h.1.le h.2) (Vertex.chart n (j + 1) i h.1 h.2) else 0
  diagonal j i := if h : j ≤ i ∧ i < n then
    F (Vertex.chart n j i h.1 h.2.le) (Vertex.chart n (j + 1) (i + 1) (by omega) h.2) else 0

private theorem primalIncrements_dualClosed {B : RhombusIndex n → Prop} (F : Vertex n → Vertex n → R)
    (hSymm : ∀ p q, F q p = -F p q)
    (hSupport : ∀ p q, ¬ (shortEdgeGraph B).Adj p q → F p q = 0)
    (hBalance : ∀ p, ∑ q : Vertex n, F p q = 0) : DualClosed (primalIncrements F) n := by
  intro j i hj hi
  let H : UnitHexagon n := ⟨j, i, hj, hi⟩
  let e := primalIncrements F
  have hSum := sum_rim_eq_zero F hSupport hBalance H
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hSum
  change F H.center (H.rim 0) + (F H.center (H.rim 1) + (F H.center (H.rim 2) +
    (F H.center (H.rim 3) + (F H.center (H.rim 4) + F H.center (H.rim 5))))) = 0 at hSum
  have hHUp : j + 1 < i + 1 ∧ i + 1 ≤ n := by omega
  have hVUp : j + 1 ≤ i + 1 ∧ i + 1 < n := by omega
  have hHDown : j < i + 1 ∧ i + 1 ≤ n := by omega
  have hDDown : j ≤ i ∧ i < n := by omega
  have hVDown : j + 1 ≤ i ∧ i < n := by omega
  have h0 : F H.center (H.rim 0) = -e.horizontal (j + 1) (i + 1) := by
    rw [show e.horizontal (j + 1) (i + 1) = -F H.center (H.rim 0) from dite_eq_left hHUp, neg_neg]
  have h1 : F H.center (H.rim 1) = e.diagonal (j + 1) (i + 1) := by
    symm
    exact dite_eq_left hVUp
  have h2 : F H.center (H.rim 2) = e.vertical (j + 1) (i + 1) := by
    symm
    exact dite_eq_left hVUp
  have h3 : F H.center (H.rim 3) = e.horizontal j (i + 1) := by
    rw [hSymm (H.rim 3) H.center, show e.horizontal j (i + 1) = -F (H.rim 3) H.center from dite_eq_left hHDown]
  have h4 : F H.center (H.rim 4) = -e.diagonal j i := by
    rw [hSymm (H.rim 4) H.center, show e.diagonal j i = F (H.rim 4) H.center from dite_eq_left hDDown]
  have h5 : F H.center (H.rim 5) = -e.vertical (j + 1) i := by
    rw [hSymm (H.rim 5) H.center, show e.vertical (j + 1) i = F (H.rim 5) H.center from dite_eq_left hVDown]
  rw [h0, h1, h2, h3, h4, h5] at hSum
  change e.vertical (j + 1) (i + 1) + e.diagonal (j + 1) (i + 1) =
    e.diagonal j i + e.vertical (j + 1) i + e.horizontal (j + 1) (i + 1) - e.horizontal j (i + 1)
  apply sub_eq_zero.mp
  convert hSum using 1
  abel

private theorem dualCrossing_primalIncrements_eq_zero_iff (F : Vertex n → Vertex n → R)
    (r : RhombusIndex n) : dualCrossing (primalIncrements F) r = 0 ↔
      F (rhombusSharedVertices r).1 (rhombusSharedVertices r).2 = 0 := by
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hin⟩))
  · exact iff_of_eq (congrArg (· = 0) (dite_eq_left ⟨hji.le, i.isLt⟩))
  · have hValid : (j : ℕ) + 1 ≤ i ∧ (i : ℕ) < n := ⟨hji, i.isLt⟩
    simp only [dualCrossing, primalIncrements, dite_eq_left hValid, neg_eq_zero]
    rfl
  · have hji' : (j : ℕ) ≤ i := hji
    have hin' : (i : ℕ) + 2 ≤ n := hin
    have hValid : (j : ℕ) < (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ n := ⟨by omega, by omega⟩
    simp only [dualCrossing, primalIncrements, dite_eq_left hValid, neg_eq_zero]
    rfl

/-- If a dual path connects the sides of every marked short edge while
avoiding all marked edges, the marked primal edges form a forest. -/
theorem shortEdgeGraph_isAcyclic_of_dual_reaches {B A : RhombusIndex n → Prop}
    (hAvoid : ∀ r, A r → ¬ (shortEdgeGraph B).Adj
      (rhombusSharedVertices r).1 (rhombusSharedVertices r).2)
    (hReach : ∀ r, B r → Relation.ReflTransGen (DualAdjacent A)
      (rhombusTriangles r).1 (rhombusTriangles r).2) :
    (shortEdgeGraph B).IsAcyclic := by
  classical
  by_contra hCycle
  obtain ⟨F, hSymm, hSupport, hBalance, p, q, hAdj, hNonzero⟩ :=
    exists_circulation_of_not_isAcyclic hCycle (c := (1 : ℤ)) one_ne_zero
  have hSum (p : Vertex n) : ∑ q : Vertex n, F p q = 0 := by
    rw [← hBalance p]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro q _ hq
    exact hSupport p q (fun h ↦ hq ((SimpleGraph.mem_neighborFinset _ _ _).mpr h))
  let e := primalIncrements F
  have he := primalIncrements_dualClosed F hSymm hSupport hSum
  have hZero (r : RhombusIndex n) (hr : A r) : dualCrossing e r = 0 :=
    (dualCrossing_primalIncrements_eq_zero_iff F r).mpr (hSupport _ _ (hAvoid r hr))
  obtain ⟨r, hr, hDir⟩ := hAdj
  have hne : dualCrossing e r ≠ 0 := by
    intro h
    have hVan := (dualCrossing_primalIncrements_eq_zero_iff F r).mp h
    rcases hDir with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> rw [hp, hq] at hVan
    · exact hNonzero hVan
    · exact hNonzero (neg_eq_zero.mp ((hSymm p q).symm.trans hVan))
  exact not_dualReaches_across_nonzero e he hZero r hne (hReach r hr)

/-- The obstruction to taking a unit step in an otherwise admissible
unit-bounded direction. -/
def BadRhombus (f v : Vertex n → ℤ) (r : RhombusIndex n) : Prop :=
  intRhombusSlack r f = 1 ∧ intRhombusSlack r v = -2

/-- If the variation spans at most one, a loss of two is exactly the low
label at both obtuse corners and the higher label at both acute corners. -/
theorem corners_of_slack_neg_two {v : Vertex n → ℤ} {r : RhombusIndex n}
    (hSpan : ∀ p q, v p - v q ≤ 1) (hSlack : intRhombusSlack r v = -2) :
    v (rhombusSharedVertices r).1 = v (rhombusSharedVertices r).2 ∧
    v (rhombusOppositeVertices r).1 = v (rhombusSharedVertices r).1 + 1 ∧
    v (rhombusOppositeVertices r).2 = v (rhombusSharedVertices r).1 + 1 := by
  have h00 := hSpan (rhombusOppositeVertices r).1 (rhombusSharedVertices r).1
  have h01 := hSpan (rhombusOppositeVertices r).1 (rhombusSharedVertices r).2
  have h10 := hSpan (rhombusOppositeVertices r).2 (rhombusSharedVertices r).1
  have h11 := hSpan (rhombusOppositeVertices r).2 (rhombusSharedVertices r).2
  change v (rhombusSharedVertices r).1 + v (rhombusSharedVertices r).2 -
    (v (rhombusOppositeVertices r).1 + v (rhombusOppositeVertices r).2) = -2 at hSlack
  omega

private theorem isInterior_iff_nat_coordinates (p : Vertex n) :
    IsInterior p ↔ 0 < col p ∧ col p < row p ∧ row p < n := by
  constructor
  · rintro ⟨hJ, hJI, hI⟩
    exact ⟨Nat.pos_of_ne_zero (fun h ↦ hJ (Fin.ext h)), hJI,
      lt_of_le_of_ne (Nat.le_of_lt_succ p.val.2.isLt) (fun h ↦ hI (Fin.ext h))⟩
  · rintro ⟨hJ, hJI, hI⟩
    exact ⟨fun h ↦ hJ.ne' (congrArg Fin.val h), hJI, fun h ↦ hI.ne (congrArg Fin.val h)⟩

private theorem interior_shared_of_interior_opposites (r : RhombusIndex n)
    (ha : IsInterior (rhombusOppositeVertices r).1) (hb : IsInterior (rhombusOppositeVertices r).2) :
    IsInterior (rhombusSharedVertices r).1 ∧ IsInterior (rhombusSharedVertices r).2 := by
  simp only [isInterior_iff_nat_coordinates] at *
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hin⟩))
  · change 0 < (j : ℕ) ∧ (j : ℕ) < (i : ℕ) + 1 ∧ (i : ℕ) + 1 < n at ha
    change 0 < (j : ℕ) + 1 ∧ (j : ℕ) + 1 < (i : ℕ) ∧ (i : ℕ) < n at hb
    change (0 < (j : ℕ) ∧ (j : ℕ) < (i : ℕ) ∧ (i : ℕ) < n) ∧
      (0 < (j : ℕ) + 1 ∧ (j : ℕ) + 1 < (i : ℕ) + 1 ∧ (i : ℕ) + 1 < n)
    omega
  · change 0 < (j : ℕ) + 2 ∧ (j : ℕ) + 2 < (i : ℕ) + 1 ∧ (i : ℕ) + 1 < n at ha
    change 0 < (j : ℕ) ∧ (j : ℕ) < (i : ℕ) ∧ (i : ℕ) < n at hb
    change (0 < (j : ℕ) + 1 ∧ (j : ℕ) + 1 < (i : ℕ) ∧ (i : ℕ) < n) ∧
      (0 < (j : ℕ) + 1 ∧ (j : ℕ) + 1 < (i : ℕ) + 1 ∧ (i : ℕ) + 1 < n)
    omega
  · change 0 < (j : ℕ) ∧ (j : ℕ) < (i : ℕ) ∧ (i : ℕ) < n at ha
    change 0 < (j : ℕ) + 1 ∧ (j : ℕ) + 1 < (i : ℕ) + 2 ∧ (i : ℕ) + 2 < n at hb
    change (0 < (j : ℕ) ∧ (j : ℕ) < (i : ℕ) + 1 ∧ (i : ℕ) + 1 < n) ∧
      (0 < (j : ℕ) + 1 ∧ (j : ℕ) + 1 < (i : ℕ) + 1 ∧ (i : ℕ) + 1 < n)
    omega

/-- Both ends of a short diagonal with double-negative slack are interior
when the variation spans at most one and vanishes on the boundary. -/
theorem interior_shared_of_slack_neg_two {v : Vertex n → ℤ} {r : RhombusIndex n}
    (hSpan : ∀ p q, v p - v q ≤ 1) (hBoundary : ∀ p, ¬ IsInterior p → v p = 0)
    (hSlack : intRhombusSlack r v = -2) :
    IsInterior (rhombusSharedVertices r).1 ∧ IsInterior (rhombusSharedVertices r).2 := by
  have hCorners := corners_of_slack_neg_two hSpan hSlack
  have hInside (hZero : v (rhombusSharedVertices r).1 = 0) :
      IsInterior (rhombusSharedVertices r).1 ∧ IsInterior (rhombusSharedVertices r).2 := by
    apply interior_shared_of_interior_opposites r
    · by_contra hn
      have h := hBoundary _ hn
      omega
    · by_contra hn
      have h := hBoundary _ hn
      omega
  constructor
  · by_contra hn
    exact hn (hInside (hBoundary _ hn)).1
  · by_contra hn
    exact hn (hInside (hCorners.1.trans (hBoundary _ hn))).2

theorem UnitHexagon.int_radial_slack (H : UnitHexagon n) (v : Vertex n → ℤ) (k : Fin 6) :
    intRhombusSlack (H.radial k) v =
      v H.center + v (H.rim k) - (v (H.rim (k - 1)) + v (H.rim (k + 1))) := by
  have h := H.radial_slack (fun p ↦ (v p : ℝ)) k
  simp only [← cast_intRhombusSlack] at h
  exact_mod_cast h

private theorem adjacent_high_of_radial_loss_two (H : UnitHexagon n) {v : Vertex n → ℤ} (k : Fin 6)
    (hSpan : ∀ p q, v p - v q ≤ 1) (hLoss : intRhombusSlack (H.radial k) v = -2) :
    v (H.rim (k - 1)) = v H.center + 1 ∧ v (H.rim (k + 1)) = v H.center + 1 := by
  rw [H.int_radial_slack] at hLoss
  have h₀ := hSpan (H.rim (k - 1)) H.center
  have h₁ := hSpan (H.rim (k + 1)) H.center
  have h₂ := hSpan (H.rim (k - 1)) (H.rim k)
  have h₃ := hSpan (H.rim (k + 1)) (H.rim k)
  omega

theorem radial_succ_succ (k : Fin 6) : k + 1 + 1 = k + 2 := by fin_cases k <;> decide
private theorem radial_add_two_pred (k : Fin 6) : k + 2 - 1 = k + 1 := by fin_cases k <;> decide
private theorem radial_add_three_pred (k : Fin 6) : k + 3 - 1 = k + 2 := by fin_cases k <;> decide
private theorem radial_pred_add_three (k : Fin 6) : k - 1 + 3 = k + 2 := by fin_cases k <;> decide
private theorem radial_pred_add_four (k : Fin 6) : k - 1 + 4 = k + 3 := by fin_cases k <;> decide
private theorem radial_add_two_add_two (k : Fin 6) : k + 2 + 2 = k - 2 := by fin_cases k <;> decide
private theorem radial_add_three_add_two (k : Fin 6) : k + 3 + 2 = k - 1 := by fin_cases k <;> decide

private theorem bad_radial_of_high_outer_and_sum_one (H : UnitHexagon n) {f v : Vertex n → ℤ}
    (hf : RhombusConcave f) (hSpan : ∀ p q, v p - v q ≤ 1)
    (hPreserve : ∀ r, intRhombusSlack r f = 0 → 0 ≤ intRhombusSlack r v) (k : Fin 6)
    (hOuter₁ : v (H.rim (k - 1)) = v H.center + 1)
    (hOuter₂ : v (H.rim (k + 2)) = v H.center + 1)
    (hSum : intRhombusSlack (H.radial k) f + intRhombusSlack (H.radial (k + 1)) f = 1) :
    BadRhombus f v (H.radial k) ∨ BadRhombus f v (H.radial (k + 1)) := by
  have hV₁ := H.int_radial_slack v k
  have hV₂ := H.int_radial_slack v (k + 1)
  rw [hOuter₁] at hV₁
  rw [add_sub_cancel_right _ (1 : Fin 6), radial_succ_succ, hOuter₂] at hV₂
  have hBound₁ := hSpan (H.rim k) (H.rim (k + 1))
  have hBound₂ := hSpan (H.rim (k + 1)) (H.rim k)
  have hF := (rhombusConcave_iff_nonneg_intRhombusSlack f).mp hf
  have hF₁ := hF (H.radial k)
  have hF₂ := hF (H.radial (k + 1))
  by_cases hT : intRhombusSlack (H.radial k) f = 0
  · right
    have h := hPreserve _ hT
    exact ⟨by omega, by omega⟩
  · left
    have hT' : intRhombusSlack (H.radial (k + 1)) f = 0 := by omega
    have h := hPreserve _ hT'
    exact ⟨by omega, by omega⟩

/-- The forward local continuation of a bad short diagonal around its
endpoint hexagon. The straight crossing of the adjacent tight rhombus
is expressed by its opposite rim vertex having the high value. -/
theorem UnitHexagon.bad_radial_forward (H : UnitHexagon n) {f v : Vertex n → ℤ}
    (hf : RhombusConcave f) (hSpan : ∀ p q, v p - v q ≤ 1)
    (hPreserve : ∀ r, intRhombusSlack r f = 0 → 0 ≤ intRhombusSlack r v) (k : Fin 6)
    (hBad : BadRhombus f v (H.radial k)) (hTight : intRhombusSlack (H.radial (k + 1)) f = 0)
    (hThrough : v (H.rim (k + 2)) = v H.center + 1) :
    BadRhombus f v (H.radial (k + 3)) ∨ BadRhombus f v (H.radial (k + 4)) := by
  have hHigh := (adjacent_high_of_radial_loss_two H k hSpan hBad.2).1
  have hSum := H.int_opposite_slack_sums f k
  rw [hBad.1, hTight, add_zero] at hSum
  have h := bad_radial_of_high_outer_and_sum_one H hf hSpan hPreserve (k + 3)
    (by rwa [radial_add_three_pred]) (by rwa [radial_add_three_add_two])
  have hSucc : k + (3 : Fin 6) + 1 = k + 4 := by fin_cases k <;> decide
  rw [hSucc] at h
  exact h hSum.symm

/-- The same local continuation when the tight adjacent rhombus lies on
the other side of the bad diagonal. -/
theorem UnitHexagon.bad_radial_backward (H : UnitHexagon n) {f v : Vertex n → ℤ}
    (hf : RhombusConcave f) (hSpan : ∀ p q, v p - v q ≤ 1)
    (hPreserve : ∀ r, intRhombusSlack r f = 0 → 0 ≤ intRhombusSlack r v) (k : Fin 6)
    (hBad : BadRhombus f v (H.radial k)) (hTight : intRhombusSlack (H.radial (k - 1)) f = 0)
    (hThrough : v (H.rim (k - 2)) = v H.center + 1) :
    BadRhombus f v (H.radial (k + 2)) ∨ BadRhombus f v (H.radial (k + 3)) := by
  have hHigh := (adjacent_high_of_radial_loss_two H k hSpan hBad.2).2
  have hSum := H.int_opposite_slack_sums f (k - 1)
  rw [sub_add_cancel _ (1 : Fin 6), radial_pred_add_three, radial_pred_add_four, hTight, hBad.1, zero_add] at hSum
  have h := bad_radial_of_high_outer_and_sum_one H hf hSpan hPreserve (k + 2)
    (by rwa [radial_add_two_pred]) (by rwa [radial_add_two_add_two])
  have hSucc : k + (2 : Fin 6) + 1 = k + 3 := by fin_cases k <;> decide
  rw [hSucc] at h
  exact h hSum.symm

/-- Every rhombus with the hexagon center on its short edge is one of the
six radial rhombi. -/
theorem UnitHexagon.exists_radial_of_shared (H : UnitHexagon n) (r : RhombusIndex n)
    (h : (rhombusSharedVertices r).1 = H.center ∨ (rhombusSharedVertices r).2 = H.center) :
    ∃ k, H.radial k = r := by
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hin⟩))
  · rcases h with he | he
    · have hJ : (j : ℕ) = H.j + 1 := congrArg col he
      have hI : (i : ℕ) = H.i + 1 := congrArg row he
      refine ⟨1, GridEdge.ofRhombus_injective ?_⟩
      apply congrArg GridEdge.diagonal
      apply Subtype.ext
      exact Prod.ext (Fin.ext hJ.symm) (Fin.ext hI.symm)
    · have hJ : (j : ℕ) + 1 = H.j + 1 := congrArg col he
      have hI : (i : ℕ) + 1 = H.i + 1 := congrArg row he
      refine ⟨4, GridEdge.ofRhombus_injective ?_⟩
      apply congrArg GridEdge.diagonal
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext
      · change H.j = (j : ℕ)
        omega
      · change H.i = (i : ℕ)
        omega
  · rcases h with he | he
    · have hJ : (j : ℕ) + 1 = H.j + 1 := congrArg col he
      have hI : (i : ℕ) = H.i + 1 := congrArg row he
      refine ⟨2, GridEdge.ofRhombus_injective ?_⟩
      apply congrArg GridEdge.vertical
      apply Subtype.ext
      exact Prod.ext (Fin.ext hJ.symm) (Fin.ext hI.symm)
    · have hJ : (j : ℕ) + 1 = H.j + 1 := congrArg col he
      have hI : (i : ℕ) + 1 = H.i + 1 := congrArg row he
      refine ⟨5, GridEdge.ofRhombus_injective ?_⟩
      apply congrArg GridEdge.vertical
      apply Subtype.ext
      refine Prod.ext (Fin.ext hJ.symm) (Fin.ext ?_)
      change H.i = (i : ℕ)
      omega
  · rcases h with he | he
    · have hJ : (j : ℕ) = H.j + 1 := congrArg col he
      have hI : (i : ℕ) + 1 = H.i + 1 := congrArg row he
      refine ⟨0, GridEdge.ofRhombus_injective ?_⟩
      apply congrArg GridEdge.horizontal
      apply Subtype.ext
      refine Prod.ext (Fin.ext hJ.symm) (Fin.ext ?_)
      change H.i = (i : ℕ)
      omega
    · have hJ : (j : ℕ) + 1 = H.j + 1 := congrArg col he
      have hI : (i : ℕ) + 1 = H.i + 1 := congrArg row he
      refine ⟨3, GridEdge.ofRhombus_injective ?_⟩
      apply congrArg GridEdge.horizontal
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext
      · change H.j = (j : ℕ)
        omega
      · change H.i = (i : ℕ)
        omega

/-- The two straight-blocker cases of the local propagation both supply
a different bad edge at the given endpoint. -/
theorem UnitHexagon.bad_edge_continues_of_straight_blocker (H : UnitHexagon n) {f v : Vertex n → ℤ}
    (hf : RhombusConcave f) (hSpan : ∀ p q, v p - v q ≤ 1)
    (hPreserve : ∀ r, intRhombusSlack r f = 0 → 0 ≤ intRhombusSlack r v) (k : Fin 6)
    (hBad : BadRhombus f v (H.radial k))
    (hBlocker : (intRhombusSlack (H.radial (k + 1)) f = 0 ∧ v (H.rim (k + 2)) = v H.center + 1) ∨
      (intRhombusSlack (H.radial (k - 1)) f = 0 ∧ v (H.rim (k - 2)) = v H.center + 1)) :
    ∃ z, (shortEdgeGraph (BadRhombus f v)).Adj H.center z ∧ z ≠ H.rim k := by
  have hExtend (l : Fin 6) (hne : l ≠ k) (hb : BadRhombus f v (H.radial l)) :
      ∃ z, (shortEdgeGraph (BadRhombus f v)).Adj H.center z ∧ z ≠ H.rim k := by
    refine ⟨H.rim l, ⟨H.radial l, hb, ?_⟩, fun he ↦ hne (H.rim_injective he)⟩
    rcases H.radial_shared_vertices l with he | he
    · exact Or.inl ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    · exact Or.inr ⟨congrArg Prod.snd he, congrArg Prod.fst he⟩
  have hNe₂ : k + (2 : Fin 6) ≠ k := by fin_cases k <;> decide
  have hNe₃ : k + (3 : Fin 6) ≠ k := by fin_cases k <;> decide
  have hNe₄ : k + (4 : Fin 6) ≠ k := by fin_cases k <;> decide
  rcases hBlocker with ⟨hT, hHigh⟩ | ⟨hT, hHigh⟩
  · exact (H.bad_radial_forward hf hSpan hPreserve k hBad hT hHigh).elim
      (hExtend (k + 3) hNe₃) (hExtend (k + 4) hNe₄)
  · exact (H.bad_radial_backward hf hSpan hPreserve k hBad hT hHigh).elim
      (hExtend (k + 2) hNe₂) (hExtend (k + 3) hNe₃)

/-- The primal diagonals of bad rhombi form a forest if the support of
the variation can connect both triangles of each bad rhombus. -/
theorem badShortEdgeGraph_isAcyclic {f v : Vertex n → ℤ} (hSpan : ∀ p q, v p - v q ≤ 1)
    (hReach : ∀ r, BadRhombus f v r →
      Relation.ReflTransGen (DualAdjacent fun s ↦
        v (rhombusSharedVertices s).1 ≠ v (rhombusSharedVertices s).2)
        (rhombusTriangles r).1 (rhombusTriangles r).2) : (shortEdgeGraph (BadRhombus f v)).IsAcyclic := by
  apply shortEdgeGraph_isAcyclic_of_dual_reaches _ hReach
  rintro r hr ⟨s, hs, ⟨he, hf⟩ | ⟨he, hf⟩⟩
  · exact hr (he ▸ hf ▸ (corners_of_slack_neg_two hSpan hs.2).1)
  · exact hr (he ▸ hf ▸ (corners_of_slack_neg_two hSpan hs.2).1.symm)

/-- A nonempty family of bad diagonals that continues at both ends would
contradict the connectedness of the support of the variation. -/
theorem no_badRhombus_of_dual_reaches_and_extension {f v : Vertex n → ℤ}
    (hSpan : ∀ p q, v p - v q ≤ 1)
    (hReach : ∀ r, BadRhombus f v r →
      Relation.ReflTransGen (DualAdjacent fun s ↦
        v (rhombusSharedVertices s).1 ≠ v (rhombusSharedVertices s).2)
        (rhombusTriangles r).1 (rhombusTriangles r).2)
    (hExtend : ∀ {p q}, (shortEdgeGraph (BadRhombus f v)).Adj p q →
      ∃ z, (shortEdgeGraph (BadRhombus f v)).Adj p z ∧ z ≠ q) : ∀ r, ¬ BadRhombus f v r := by
  intro r hr
  let G := shortEdgeGraph (BadRhombus f v)
  have hAcyclic := badShortEdgeGraph_isAcyclic hSpan hReach
  let : Nonempty (Vertex n) := ⟨Vertex.origin n⟩
  obtain ⟨p, q, w, hw, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have he : G.Adj (rhombusSharedVertices r).1 (rhombusSharedVertices r).2 := ⟨r, hr, Or.inl ⟨rfl, rfl⟩⟩
  have hwNonempty : ¬ w.Nil := by
    intro hNil
    have hLe := hmax _ _ he.toWalk he.isPath_toWalk
    cases hNil
    simp at hLe
  obtain ⟨z, hz, hne⟩ := hExtend (w.adj_snd hwNonempty)
  have hzMem : z ∈ w.support := by
    by_contra hzAbsent
    have hLe := hmax z q (w.cons hz.symm) (hw.cons hzAbsent)
    rw [SimpleGraph.Walk.length_cons] at hLe
    omega
  exact hne (hAcyclic.eq_snd_of_adj_start hw hz hzMem)

/-- In a support-minimal assignment, all unit triangles incident to a
nonzero side are connected through nonzero sides. -/
theorem dualReaches_of_support_minimal (δ : GridEdge n → ℤ)
    (hBoundary : ∀ e, e.dualRhombus = none → δ e = 0)
    (hClosed : ∀ t, ∑ d, δ (triangleSide t d) = 0)
    (hMinimal : ∀ η : GridEdge n → ℤ, (∀ e, e.dualRhombus = none → η e = 0) →
      (∀ t, ∑ d, η (triangleSide t d) = 0) → (∃ e, η e ≠ 0) →
      (∀ e, η e = 0 ∨ η e = δ e) → ∀ e, δ e ≠ 0 → η e ≠ 0)
    {u t : UnitTriangle n} (hu : ∃ d, δ (triangleSide u d) ≠ 0) (ht : ∃ d, δ (triangleSide t d) ≠ 0) :
    Relation.ReflTransGen (DualAdjacent fun r ↦ δ (GridEdge.ofRhombus r) ≠ 0) u t := by
  classical
  let A (r : RhombusIndex n) := δ (GridEdge.ofRhombus r) ≠ 0
  let reached := Relation.ReflTransGen (DualAdjacent A) u
  let η (e : GridEdge n) := if reached (.inl e.upTriangle) then δ e else 0
  have hSide (t : UnitTriangle n) (d : EdgeOrientation) :
      η (triangleSide t d) = if reached t then δ (triangleSide t d) else 0 := by
    let e := triangleSide t d
    change η e = if reached t then δ e else 0
    by_cases he : δ e = 0
    · simp [η, he]
    · have hMem : e ∈ triangleSides t := triangleSide_mem_triangleSides t d
      suffices hEq : reached (.inl e.upTriangle) ↔ reached t by
        change (if reached (.inl e.upTriangle) then δ e else 0) = _
        rw [hEq]
      rcases t with p | p
      · have hUp := (mem_triangleSides_up_iff e p).mp hMem
        rw [hUp]
      · obtain ⟨r, hr, hDown⟩ := (mem_triangleSides_down_iff e p).mp hMem
        have hShort := GridEdge.ofRhombus_of_dualRhombus hr
        have hUp : (rhombusTriangles r).1 = .inl e.upTriangle := by
          rw [← GridEdge.upTriangle_ofRhombus, hShort]
        have hA : A r := by simpa only [A, hShort] using he
        exact ⟨fun h ↦ h.tail ⟨r, hA, Or.inl ⟨hUp, hDown⟩⟩,
          fun h ↦ h.tail ⟨r, hA, Or.inr ⟨hDown, hUp⟩⟩⟩
  have hB (e : GridEdge n) (h : e.dualRhombus = none) : η e = 0 := by simp [η, hBoundary e h]
  have hC (t : UnitTriangle n) : ∑ d, η (triangleSide t d) = 0 := by
    simp_rw [hSide]
    by_cases h : reached t
    · simp only [ite_eq_left h, hClosed]
    · simp only [ite_eq_right h, Finset.sum_const_zero]
  have hN : ∃ e, η e ≠ 0 := by
    obtain ⟨d, hd⟩ := hu
    refine ⟨triangleSide u d, ?_⟩
    have h : reached u := .refl
    simpa only [hSide, ite_eq_left h] using hd
  have hRest (e : GridEdge n) : η e = 0 ∨ η e = δ e := by
    by_cases h : reached (.inl e.upTriangle) <;> simp [η, h]
  obtain ⟨d, hd⟩ := ht
  have hHit := hMinimal η hB hC hN hRest (triangleSide t d) hd
  by_contra hn
  apply hHit
  rw [hSide, ite_eq_right (show ¬ reached t from hn)]

private theorem signedLabel_short_eq_zero_iff {A : Type*} [AddCommGroup A]
    (f : Vertex n → A) (r : RhombusIndex n) : (GridEdge.ofRhombus r).signedLabel f = 0 ↔
      f (rhombusSharedVertices r).1 = f (rhombusSharedVertices r).2 := by
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hin⟩))
  · exact sub_eq_zero
  · exact sub_eq_zero.trans eq_comm
  · exact sub_eq_zero.trans eq_comm

/-- At a bad rhombus, each incident triangle has a nonzero side, so a
support-minimal integrated assignment connects its two sides. -/
theorem dualReaches_bad_of_support_minimal (δ : GridEdge n → ℤ)
    (hBoundary : ∀ e, e.dualRhombus = none → δ e = 0)
    (hClosed : ∀ t, ∑ d, δ (triangleSide t d) = 0)
    (hUnit : ∀ e, -1 ≤ δ e ∧ δ e ≤ 1)
    (hMinimal : ∀ η : GridEdge n → ℤ, (∀ e, e.dualRhombus = none → η e = 0) →
      (∀ t, ∑ d, η (triangleSide t d) = 0) → (∃ e, η e ≠ 0) →
      (∀ e, η e = 0 ∨ η e = δ e) → ∀ e, δ e ≠ 0 → η e ≠ 0)
    {f : Vertex n → ℤ} {r : RhombusIndex n}
    (hBad : BadRhombus f ((GridEdge.intCoordinateIncrements δ).potential n) r) :
    let v := (GridEdge.intCoordinateIncrements δ).potential n
    Relation.ReflTransGen (DualAdjacent fun s ↦
      v (rhombusSharedVertices s).1 ≠ v (rhombusSharedVertices s).2)
      (rhombusTriangles r).1 (rhombusTriangles r).2 := by
  let e := GridEdge.intCoordinateIncrements δ
  let v := e.potential n
  have he := GridEdge.intCoordinateIncrements_closed δ hClosed
  have hSlack : intRhombusSlack r v = -2 := hBad.2
  rw [e.intRhombusSlack_potential he, GridEdge.intCoordinateIncrements_intSlackChange] at hSlack
  have h₁ := hUnit (GridEdge.slackEdges r).1
  have h₂ := hUnit (GridEdge.slackEdges r).2
  have hL : δ (GridEdge.slackEdges r).1 ≠ 0 := by omega
  have hR : δ (GridEdge.slackEdges r).2 ≠ 0 := by omega
  have hPair : (∃ d, δ (triangleSide (rhombusTriangles r).1 d) ≠ 0) ∧
      (∃ d, δ (triangleSide (rhombusTriangles r).2 d) ≠ 0) := by
    cases r with
    | inl s => exact ⟨⟨.horizontal, hL⟩, ⟨.horizontal, hR⟩⟩
    | inr s =>
      cases s with
      | inl s => exact ⟨⟨.horizontal, hR⟩, ⟨.horizontal, hL⟩⟩
      | inr s => exact ⟨⟨.vertical, hL⟩, ⟨.vertical, hR⟩⟩
  apply Relation.ReflTransGen.mono _ _ _
    (dualReaches_of_support_minimal δ hBoundary hClosed hMinimal hPair.1 hPair.2)
  rintro a b ⟨s, hs, hAdj⟩
  refine ⟨s, ?_, hAdj⟩
  intro hEq
  apply hs
  rw [← GridEdge.signedLabel_intCoordinatePotential δ he (GridEdge.ofRhombus s)]
  exact (signedLabel_short_eq_zero_iff v s).mpr hEq

/-- For a support-minimal unit assignment that preserves all tight rhombi,
the bad-diagonal continuation condition suffices for the integral step.
This is the global implication of the shortest-cycle argument. -/
theorem exists_second_integerHive_of_bad_extension {b : HiveBoundary n ℤ} (h : Fibre b)
    (δ : GridEdge n → ℤ) (hBoundary : ∀ e, e.dualRhombus = none → δ e = 0)
    (hClosed : ∀ t, ∑ d, δ (triangleSide t d) = 0) (hNonzero : ∃ e, δ e ≠ 0)
    (hUnit : ∀ e, -1 ≤ δ e ∧ δ e ≤ 1)
    (hMinimal : ∀ η : GridEdge n → ℤ, (∀ e, e.dualRhombus = none → η e = 0) →
      (∀ t, ∑ d, η (triangleSide t d) = 0) → (∃ e, η e ≠ 0) →
      (∀ e, η e = 0 ∨ η e = δ e) → ∀ e, δ e ≠ 0 → η e ≠ 0)
    (hSpan : let v := (GridEdge.intCoordinateIncrements δ).potential n
      ∀ p q, v p - v q ≤ 1)
    (hTight : let v := (GridEdge.intCoordinateIncrements δ).potential n
      ∀ r, intRhombusSlack r h.val.val = 0 → 0 ≤ intRhombusSlack r v)
    (hExtend : let G := shortEdgeGraph (BadRhombus h.val.val ((GridEdge.intCoordinateIncrements δ).potential n))
      ∀ {p q}, G.Adj p q → ∃ z, G.Adj p z ∧ z ≠ q) : ∃ g : Fibre b, g ≠ h := by
  let e := GridEdge.intCoordinateIncrements δ
  let v := e.potential n
  have he := GridEdge.intCoordinateIncrements_closed δ hClosed
  have hEUnit := GridEdge.intCoordinateIncrements_unitBounded δ hUnit
  have hNoBad : ∀ r, ¬ BadRhombus h.val.val v r :=
    no_badRhombus_of_dual_reaches_and_extension hSpan
      (fun _ hr ↦ dualReaches_bad_of_support_minimal δ hBoundary hClosed hUnit hMinimal hr) hExtend
  have hOne (r : RhombusIndex n) (hr : intRhombusSlack r h.val.val = 1) : -1 ≤ e.intSlackChange r := by
    by_contra hn
    have hBound := (e.intSlackChange_bounds hEUnit r).1
    have hLoss : e.intSlackChange r = -2 := by omega
    exact hNoBad r ⟨hr, (e.intRhombusSlack_potential he r).trans hLoss⟩
  obtain ⟨s, hs⟩ := hNonzero
  obtain ⟨g, hDiff, _⟩ := exists_second_integerHive_of_unit_step h e he
    (GridEdge.intCoordinateIncrements_boundaryZero δ hBoundary)
    (GridEdge.intCoordinateIncrements_hasNonzeroEdge δ s hs) hEUnit
    (fun r hr ↦ by rw [← e.intRhombusSlack_potential he r]; exact hTight r hr) hOne
  exact ⟨g, hDiff⟩

end QtSelection.LR.Hive.Fulton
