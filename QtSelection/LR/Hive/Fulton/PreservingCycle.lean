import QtSelection.LR.Hive.Fulton.Detour

/-!
# Admissible cycles preserve flat rhombi

A negative acute contribution requires one counterclockwise turn. A
negative obtuse contribution requires two consecutive clockwise turns
across the shared side. The native turn restrictions exclude both
contributions at a flat rhombus.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation

variable {n : ℕ}

private theorem cw_ne_ccw (d : EdgeOrientation) : d.cw ≠ d.ccw := by
  cases d <;> decide

namespace DirectedTurn

/-- The counterclockwise acute turn through one of the two triangles of a
rhombus. -/
def acuteTurn (r : RhombusIndex n) (t : UnitTriangle n) : DirectedTurn n :=
  let d := (GridEdge.ofRhombus r).orientation
  ⟨t, d.ccw, d.cw, (cw_ne_ccw d).symm⟩

/-- The first clockwise turn of an obtuse traversal. -/
def clockwiseIntoShort (r : RhombusIndex n) (t : UnitTriangle n) : DirectedTurn n :=
  let d := (GridEdge.ofRhombus r).orientation
  ⟨t, d.ccw, d, (EdgeOrientation.ccw_ne_self d)⟩

/-- The second clockwise turn of an obtuse traversal. -/
def clockwiseOutOfShort (r : RhombusIndex n) (t : UnitTriangle n) : DirectedTurn n :=
  let d := (GridEdge.ofRhombus r).orientation
  ⟨t, d, d.cw, (EdgeOrientation.cw_ne_self d).symm⟩

private theorem triangleSide_short (r : RhombusIndex n) {t : UnitTriangle n}
    (ht : t = (rhombusTriangles r).1 ∨ t = (rhombusTriangles r).2) :
    triangleSide t (GridEdge.ofRhombus r).orientation = GridEdge.ofRhombus r := by
  rcases ht with rfl | rfl
  · exact triangleSide_eq_of_mem_triangleSides (shortEdge_mem_triangleSides r).1
  · exact triangleSide_eq_of_mem_triangleSides (shortEdge_mem_triangleSides r).2

private theorem acuteTurn_not_allowed {h : Vertex n → ℝ} {r : RhombusIndex n}
    (hr : rhombusSlack r h = 0) {t : UnitTriangle n}
    (ht : t = (rhombusTriangles r).1 ∨ t = (rhombusTriangles r).2) :
    ¬ (acuteTurn r t).Allowed h := by
  intro hAllowed
  have hCCW : (acuteTurn r t).IsCounterclockwise := (EdgeOrientation.ccw_ccw _).symm
  apply hAllowed hCCW
  change FlatSide h (triangleSide t (GridEdge.ofRhombus r).orientation.ccw.cw)
  rw [EdgeOrientation.cw_ccw, triangleSide_short r ht]
  exact ⟨r, GridEdge.dualRhombus_ofRhombus r, hr⟩

private theorem clockwiseShort_follows (r : RhombusIndex n) {t u : UnitTriangle n}
    (ht : t = (rhombusTriangles r).1 ∨ t = (rhombusTriangles r).2)
    (hu : u = (rhombusTriangles r).1 ∨ u = (rhombusTriangles r).2) (hne : t ≠ u) :
    (clockwiseIntoShort r t).Follows (clockwiseOutOfShort r u) := by
  exact ⟨(triangleSide_short r ht).trans (triangleSide_short r hu).symm, hne⟩

private theorem clockwiseShort_not_allowedPair {h : Vertex n → ℝ} {r : RhombusIndex n}
    (hr : rhombusSlack r h = 0) {t u : UnitTriangle n}
    (ht : t = (rhombusTriangles r).1 ∨ t = (rhombusTriangles r).2) :
    ¬ (clockwiseIntoShort r t).AllowedPair h (clockwiseOutOfShort r u) := by
  intro hAllowed
  have hCW : (clockwiseIntoShort r t).IsClockwise := (EdgeOrientation.cw_ccw _).symm
  apply hAllowed hCW rfl
  change FlatSide h (triangleSide t (GridEdge.ofRhombus r).orientation)
  rw [triangleSide_short r ht]
  exact ⟨r, GridEdge.dualRhombus_ofRhombus r, hr⟩

end DirectedTurn

private def rhombusSign (r : RhombusIndex n) : ℝ :=
  match r with
  | .inl _ => -1
  | .inr _ => 1

/-- Read the three incoming throughputs of each triangle in terms of the
oriented perimeter and the shared side of its rhombus. -/
private theorem rhombusTurn_readback (f : Vertex n → ℝ) (r : RhombusIndex n) :
    let u := (rhombusTriangles r).1
    let d := (rhombusTriangles r).2
    let e := (GridEdge.ofRhombus r).orientation
    let φ := fun k ↦ GridEdge.signedLabel f k
    let p := rhombusPerimeter f r
    let diag := rhombusDiagonal f r
    let sign := rhombusSign r
    (triangleIncoming φ u e = sign * diag ∧ triangleIncoming φ d e = -(sign * diag)) ∧
    (triangleIncoming φ u e.ccw = if sign = 1 then p 2 else -p 3) ∧
    (triangleIncoming φ u e.cw = if sign = 1 then p 3 else -p 2) ∧
    (triangleIncoming φ d e.ccw = if sign = 1 then p 0 else -p 1) ∧
    (triangleIncoming φ d e.cw = if sign = 1 then p 1 else -p 0) := by
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hi⟩))
  · let r : RhombusIndex n := .inl ⟨(j, i), hji⟩
    simp only [rhombusSign, neg_one_mul]
    norm_num only [show (-1 : ℝ) ≠ 1 by norm_num, ite_false]
    let P := f (rhombusSharedVertices r).1
    let Q := f (rhombusSharedVertices r).2
    let U := f (rhombusOppositeVertices r).2
    let V := f (rhombusOppositeVertices r).1
    refine ⟨⟨?_, ?_⟩, ?_, ?_, rfl, ?_⟩
    · change P - Q = -(Q - P)
      exact (neg_sub _ _).symm
    · change -(P - Q) = -( -(Q - P))
      ring
    · change V - P = -(P - V)
      exact (neg_sub _ _).symm
    · change Q - V = -(V - Q)
      exact (neg_sub _ _).symm
    · have hj : (j : ℕ) < i := hji
      have hPred : (i : ℕ) - 1 + 1 = i := by omega
      change -(f (Vertex.chart n ((j : ℕ) + 1) ((i : ℕ) - 1 + 1) (by omega) (by omega)) -
        f (Vertex.chart n j ((i : ℕ) - 1 + 1) (by omega) (by omega))) =
        -(f (Vertex.chart n ((j : ℕ) + 1) i (by omega) (by omega)) -
          f (Vertex.chart n j i (by omega) (by omega)))
      simp only [hPred]
  · let r : RhombusIndex n := .inr (.inl ⟨(j, i), hji⟩)
    have hj : (j : ℕ) < i := hji
    have hPred : (i : ℕ) - 1 + 1 = i := by omega
    have hDown : triangleIncoming (fun e : GridEdge n ↦ e.signedLabel f) (rhombusTriangles r).2
        .horizontal = rhombusPerimeter f r 0 := by
      change -(f (Vertex.chart n ((j : ℕ) + 1) ((i : ℕ) - 1 + 1) (by omega) (by omega)) -
        f (Vertex.chart n j ((i : ℕ) - 1 + 1) (by omega) (by omega))) =
        f (Vertex.chart n j i (by omega) (by omega)) -
          f (Vertex.chart n ((j : ℕ) + 1) i (by omega) (by omega))
      simp only [hPred, neg_sub]
    simp only [rhombusSign, one_mul, ite_true]
    refine ⟨⟨rfl, rfl⟩, rfl, rfl, hDown, ?_⟩
    let Q := f (rhombusSharedVertices r).2
    let U := f (rhombusOppositeVertices r).2
    change -(U - Q) = Q - U
    exact neg_sub _ _
  · let r : RhombusIndex n := .inr (.inr ⟨⟨(j, i), hji⟩, hi⟩)
    simp only [rhombusSign, one_mul, ite_true]
    let P := f (rhombusSharedVertices r).1
    let Q := f (rhombusSharedVertices r).2
    let U := f (rhombusOppositeVertices r).2
    refine ⟨⟨rfl, rfl⟩, rfl, rfl, ?_, ?_⟩
    · change -(P - U) = U - P
      exact neg_sub _ _
    · change -(U - Q) = Q - U
      exact neg_sub _ _

private theorem rhombusSign_cases (r : RhombusIndex n) : rhombusSign r = 1 ∨ rhombusSign r = -1 := by
  cases r <;> simp [rhombusSign]

/-- A negative acute contribution in the upper triangle occurs exactly
when the corresponding turn is supported. -/
theorem upAcute_negativeSupported_iff (f : Vertex n → ℝ) (r : RhombusIndex n) :
    RhombusCorner.upAcute.negativeSupported f r ↔
      (DirectedTurn.acuteTurn r (rhombusTriangles r).1).Supported (fun e ↦ e.signedLabel f) := by
  obtain ⟨_, hIn, hOut, _, _⟩ := rhombusTurn_readback f r
  change (0 < rhombusPerimeter f r 2 ∧ rhombusPerimeter f r 3 < 0) ↔ _
  simp only [DirectedTurn.Supported, DirectedTurn.acuteTurn]
  rw [hIn, hOut]
  rcases rhombusSign_cases r with h | h
  · simp [h]
  · have hn : (-1 : ℝ) ≠ 1 := by norm_num
    simp [h, hn, and_comm]

/-- A negative acute contribution in the lower triangle occurs exactly
when the corresponding turn is supported. -/
theorem downAcute_negativeSupported_iff (f : Vertex n → ℝ) (r : RhombusIndex n) :
    RhombusCorner.downAcute.negativeSupported f r ↔
      (DirectedTurn.acuteTurn r (rhombusTriangles r).2).Supported (fun e ↦ e.signedLabel f) := by
  obtain ⟨_, _, _, hIn, hOut⟩ := rhombusTurn_readback f r
  change (0 < rhombusPerimeter f r 0 ∧ rhombusPerimeter f r 1 < 0) ↔ _
  simp only [DirectedTurn.Supported, DirectedTurn.acuteTurn]
  rw [hIn, hOut]
  rcases rhombusSign_cases r with h | h
  · simp [h]
  · have hn : (-1 : ℝ) ≠ 1 := by norm_num
    simp [h, hn, and_comm]

/-- The two orientations of a negative obtuse traversal are exactly the
two supported clockwise pairs across the short side. -/
theorem obtuse_negativeSupported_iff (f : Vertex n → ℝ) (r : RhombusIndex n) :
    let U := (rhombusTriangles r).1
    let D := (rhombusTriangles r).2
    let φ := fun e : GridEdge n ↦ e.signedLabel f
    (RhombusCorner.firstObtuse.negativeSupported f r ∨
      RhombusCorner.secondObtuse.negativeSupported f r) ↔
    ((DirectedTurn.clockwiseIntoShort r U).Supported φ ∧
      (DirectedTurn.clockwiseOutOfShort r D).Supported φ) ∨
    ((DirectedTurn.clockwiseIntoShort r D).Supported φ ∧
      (DirectedTurn.clockwiseOutOfShort r U).Supported φ) := by
  obtain ⟨⟨hUShort, hDShort⟩, hUIn, hUOut, hDIn, hDOut⟩ := rhombusTurn_readback f r
  simp only [RhombusCorner.negativeSupported, DirectedTurn.Supported, DirectedTurn.clockwiseIntoShort,
    DirectedTurn.clockwiseOutOfShort, hUShort, hDShort, hUIn, hUOut, hDIn, hDOut]
  rcases rhombusSign_cases r with h | h
  · simp only [h, one_mul, ite_true, neg_neg_iff_pos, neg_pos]
    tauto
  · have hn : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [h, hn, ite_false, neg_one_mul, neg_neg, neg_neg_iff_pos, neg_pos]
    tauto

private theorem rhombusTriangles_ne (r : RhombusIndex n) :
    (rhombusTriangles r).1 ≠ (rhombusTriangles r).2 := by
  obtain ⟨u, hu⟩ := rhombusTriangles_has_up r
  obtain ⟨d, hd⟩ := rhombusTriangles_has_down r
  rw [hu, hd]
  exact Sum.inl_ne_inr

/-- A negative contribution at a flat rhombus is a forbidden turn or
two forbidden consecutive turns in the geometric trace. -/
theorem negativeSupported_of_flat_forbids_turn {h f : Vertex n → ℝ} {r : RhombusIndex n}
    (hr : rhombusSlack r h = 0) {c : RhombusCorner} (hc : c.negativeSupported f r) :
    let φ := fun e : GridEdge n ↦ e.signedLabel f
    (∃ t : DirectedTurn n, t.Supported φ ∧ ¬ t.Allowed h) ∨
      ∃ t u : DirectedTurn n, t.Supported φ ∧ u.Supported φ ∧
        t.Follows u ∧ ¬ t.AllowedPair h u := by
  let U := (rhombusTriangles r).1
  let D := (rhombusTriangles r).2
  let φ := fun e : GridEdge n ↦ e.signedLabel f
  have hUD : U ≠ D := rhombusTriangles_ne r
  have hUpDown
      (h₁ : (DirectedTurn.clockwiseIntoShort r U).Supported φ)
      (h₂ : (DirectedTurn.clockwiseOutOfShort r D).Supported φ) :
      ∃ t u : DirectedTurn n, t.Supported φ ∧ u.Supported φ ∧
        t.Follows u ∧ ¬ t.AllowedPair h u :=
    ⟨_, _, h₁, h₂, DirectedTurn.clockwiseShort_follows r (.inl rfl) (.inr rfl) hUD,
      DirectedTurn.clockwiseShort_not_allowedPair hr (.inl rfl)⟩
  have hDownUp
      (h₁ : (DirectedTurn.clockwiseIntoShort r D).Supported φ)
      (h₂ : (DirectedTurn.clockwiseOutOfShort r U).Supported φ) :
      ∃ t u : DirectedTurn n, t.Supported φ ∧ u.Supported φ ∧
        t.Follows u ∧ ¬ t.AllowedPair h u :=
    ⟨_, _, h₁, h₂, DirectedTurn.clockwiseShort_follows r (.inr rfl) (.inl rfl) hUD.symm,
      DirectedTurn.clockwiseShort_not_allowedPair hr (.inr rfl)⟩
  have hObtuse
      (hc : RhombusCorner.firstObtuse.negativeSupported f r ∨
        RhombusCorner.secondObtuse.negativeSupported f r) :
      ∃ t u : DirectedTurn n, t.Supported φ ∧ u.Supported φ ∧
        t.Follows u ∧ ¬ t.AllowedPair h u := by
    rcases (obtuse_negativeSupported_iff f r).mp hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact hUpDown h₁ h₂
    · exact hDownUp h₁ h₂
  cases c with
  | downAcute =>
    exact .inl ⟨_, (downAcute_negativeSupported_iff f r).mp hc,
      DirectedTurn.acuteTurn_not_allowed hr (.inr rfl)⟩
  | upAcute =>
    exact .inl ⟨_, (upAcute_negativeSupported_iff f r).mp hc,
      DirectedTurn.acuteTurn_not_allowed hr (.inl rfl)⟩
  | firstObtuse => exact .inr (hObtuse (.inl hc))
  | secondObtuse => exact .inr (hObtuse (.inr hc))

private theorem negativeSupported_intCast (f : Vertex n → ℤ) (r : RhombusIndex n)
    (c : RhombusCorner) :
    c.negativeSupported (fun x ↦ (f x : ℝ)) r ↔ c.negativeSupported f r := by
  have hP (k : Fin 4) :
      rhombusPerimeter (fun x ↦ (f x : ℝ)) r k = ((rhombusPerimeter f r k : ℤ) : ℝ) := by
    fin_cases k <;> simp [rhombusPerimeter]
  have hD : rhombusDiagonal (fun x ↦ (f x : ℝ)) r = ((rhombusDiagonal f r : ℤ) : ℝ) := by
    simp [rhombusDiagonal]
  cases c <;> simp only [RhombusCorner.negativeSupported, hP, hD, Int.cast_pos, Int.cast_lt_zero]

/-- The integer potential of a simple cycle preserves every flat rhombus
if its cyclic turns and neighboring cyclic turn pairs are admissible. -/
theorem flat_preserving_of_allowed_cycle {h : Vertex n → ℝ} {a : TurnVertex n}
    {p : (turnGraph n).Walk a a} (hp : p.IsCycle)
    (hTurn : ∀ t : DirectedTurn n, t.OccursCyclically p hp.not_nil → t.Allowed h)
    (hPair : ∀ t u : DirectedTurn n, t.OccursCyclically p hp.not_nil →
      u.OccursCyclically p hp.not_nil → t.Follows u → t.AllowedPair h u) :
    ∀ r : RhombusIndex n, rhombusSlack r h = 0 → 0 ≤ intRhombusSlack r (cyclePotential p) := by
  intro r hr
  by_contra! hNeg
  obtain ⟨c, hc⟩ := (intRhombusSlack_lt_zero_iff_of_binary r (cyclePotential_binary p hp)).mp hNeg
  have hReal := (negativeSupported_intCast (cyclePotential p) r c).mpr hc
  have hOccurs (t : DirectedTurn n) :
      t.Supported (fun e ↦ e.signedLabel (fun x ↦ (cyclePotential p x : ℝ))) →
        t.OccursCyclically p hp.not_nil := by
    intro ht
    apply (occursCyclically_iff_supported_cyclePotential hp t).mpr
    simpa only [GridEdge.signedLabel_intCast] using ht
  rcases negativeSupported_of_flat_forbids_turn hr hReal with ⟨t, ht, hNo⟩ | ⟨t, u, ht, hu, hf, hNo⟩
  · exact hNo (hTurn t (hOccurs t ht))
  · exact hNo (hPair t u (hOccurs t ht) (hOccurs u hu) hf)

/-- Among simple cycles preserving all flat rhombi, one has minimum
length. It can be based at any vertex of the native subdivided graph. -/
theorem exists_shortest_flat_preserving_cycle {h : Vertex n → ℝ}
    (hExist : ∃ (a : TurnVertex n) (p : (turnGraph n).Walk a a), p.IsCycle ∧
      ∀ r : RhombusIndex n, rhombusSlack r h = 0 → 0 ≤ intRhombusSlack r (cyclePotential p)) :
    ∃ (a : TurnVertex n) (p : (turnGraph n).Walk a a), p.IsCycle ∧
      (∀ r : RhombusIndex n, rhombusSlack r h = 0 → 0 ≤ intRhombusSlack r (cyclePotential p)) ∧
      ∀ (b : TurnVertex n) (q : (turnGraph n).Walk b b), q.IsCycle →
        (∀ r : RhombusIndex n, rhombusSlack r h = 0 → 0 ≤ intRhombusSlack r (cyclePotential q)) →
        p.length ≤ q.length := by
  classical
  let admissible (l : ℕ) : Prop :=
    ∃ (a : TurnVertex n) (p : (turnGraph n).Walk a a), p.IsCycle ∧
      (∀ r : RhombusIndex n, rhombusSlack r h = 0 → 0 ≤ intRhombusSlack r (cyclePotential p)) ∧
      p.length = l
  have hSome : ∃ l, admissible l := by
    obtain ⟨a, p, hp, hKeep⟩ := hExist
    exact ⟨p.length, a, p, hp, hKeep, rfl⟩
  obtain ⟨a, p, hp, hKeep, hLength⟩ := Nat.find_spec hSome
  refine ⟨a, p, hp, hKeep, ?_⟩
  intro b q hq hPreserve
  rw [hLength]
  exact Nat.find_min' hSome (⟨b, q, hq, hPreserve, rfl⟩ : admissible q.length)

/-- Losing two units of slack is equivalent to both acute turns occurring
in the selected simple cycle. -/
theorem intRhombusSlack_cyclePotential_eq_neg_two_iff {a : TurnVertex n}
    {p : (turnGraph n).Walk a a} (hp : p.IsCycle) (r : RhombusIndex n) :
    intRhombusSlack r (cyclePotential p) = -2 ↔
      (DirectedTurn.acuteTurn r (rhombusTriangles r).2).OccursCyclically p hp.not_nil ∧
        (DirectedTurn.acuteTurn r (rhombusTriangles r).1).OccursCyclically p hp.not_nil := by
  rw [intRhombusSlack_eq_neg_two_iff_both_negative_acute
    (UnitTurnPattern.of_binary r (cyclePotential_binary p hp))]
  have hRead (t : DirectedTurn n) : t.OccursCyclically p hp.not_nil ↔
      t.Supported (fun e ↦ e.signedLabel (fun x ↦ (cyclePotential p x : ℝ))) := by
    simpa only [GridEdge.signedLabel_intCast] using occursCyclically_iff_supported_cyclePotential hp t
  rw [hRead, hRead, ← downAcute_negativeSupported_iff, ← upAcute_negativeSupported_iff,
    negativeSupported_intCast, negativeSupported_intCast]

end QtSelection.LR.Hive.Fulton
