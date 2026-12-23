import QtSelection.LR.Hive.Fulton.Cycles
import QtSelection.LR.Hive.Fulton.TurnPatterns

/-!
# Binary potentials of support-minimal unit flows

Distinct integer level cuts of a unit edge assignment have disjoint
supports. Each cut is itself a normalized potential, and every edge it
uses keeps its original sign and value. Support minimality then implies
there is at most one nonconstant cut.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation

variable {n : ℕ}

/-- All three boundary sides have potential zero. -/
def ZeroBorder (f : Vertex n → ℤ) : Prop := ∀ p, ¬ IsInterior p → f p = 0

/-- One normalized level cut of an integer potential. -/
def levelCut (f : Vertex n → ℤ) (a : ℤ) (p : Vertex n) : ℤ :=
  (if a ≤ f p then 1 else 0) - (if a ≤ 0 then 1 else 0)

private theorem signedLabel_eq_endpoint_sub (e : GridEdge n) :
    ∃ p q : Vertex n, ∀ f : Vertex n → ℤ, e.signedLabel f = f q - f p := by
  rcases e with (⟨⟨j, i⟩, hji⟩ | ⟨⟨j, i⟩, hji⟩ | ⟨⟨j, i⟩, hji⟩)
  · have hji' : (j : ℕ) ≤ i := hji
    exact ⟨Vertex.chart n j i hji' i.isLt.le, Vertex.chart n j (i + 1) (by omega) i.isLt, fun _ ↦ rfl⟩
  · have hji' : (j : ℕ) ≤ i := hji
    exact ⟨Vertex.chart n j (i + 1) (by omega) i.isLt,
      Vertex.chart n (j + 1) (i + 1) (by omega) i.isLt, fun _ ↦ rfl⟩
  · have hji' : (j : ℕ) ≤ i := hji
    exact ⟨Vertex.chart n (j + 1) (i + 1) (by omega) i.isLt,
      Vertex.chart n j i hji' i.isLt.le, fun _ ↦ rfl⟩

private theorem levelCut_zeroBorder {f : Vertex n → ℤ} (h : ZeroBorder f) (a : ℤ) :
    ZeroBorder (levelCut f a) := by
  intro p hp
  simp [levelCut, h p hp]

private theorem levelCut_signedLabel_characterization (f : Vertex n → ℤ) (e : GridEdge n)
    (hUnit : -1 ≤ e.signedLabel f ∧ e.signedLabel f ≤ 1) (a : ℤ) :
    e.signedLabel (levelCut f a) = 0 ∨ e.signedLabel (levelCut f a) = e.signedLabel f := by
  obtain ⟨p, q, hEval⟩ := signedLabel_eq_endpoint_sub e
  rw [hEval] at hUnit
  simp only [hEval, levelCut]
  split_ifs <;> omega

private theorem levelCut_support_disjoint (f : Vertex n → ℤ) (e : GridEdge n)
    (hUnit : -1 ≤ e.signedLabel f ∧ e.signedLabel f ≤ 1) {a b : ℤ}
    (ha : e.signedLabel (levelCut f a) ≠ 0) (hb : e.signedLabel (levelCut f b) ≠ 0) : a = b := by
  obtain ⟨p, q, hEval⟩ := signedLabel_eq_endpoint_sub e
  rw [hEval] at hUnit
  simp only [hEval, levelCut] at ha hb
  split_ifs at ha hb <;> omega

/-- A minimal closed unit assignment can have only one nonconstant
level cut. In particular its integrated potential is a binary labeling
or its negative. -/
theorem potential_is_binary_of_support_minimal {f : Vertex n → ℤ} (hBorder : ZeroBorder f)
    (hUnit : ∀ e : GridEdge n, -1 ≤ e.signedLabel f ∧ e.signedLabel f ≤ 1)
    (hMin : ∀ g : Vertex n → ℤ, ZeroBorder g → (∃ e : GridEdge n, e.signedLabel g ≠ 0) →
      (∀ e : GridEdge n, e.signedLabel g = 0 ∨ e.signedLabel g = e.signedLabel f) →
      ∀ e : GridEdge n, e.signedLabel f ≠ 0 → e.signedLabel g ≠ 0) :
    (∀ p, f p = 0 ∨ f p = 1) ∨ (∀ p, f p = 0 ∨ f p = -1) := by
  have hCut (a : ℤ) (ha : ∃ p, levelCut f a p ≠ 0) :
      ∃ e : GridEdge n, e.signedLabel (levelCut f a) ≠ 0 := by
    apply exists_nonzero_signedLabel_of_origin_eq_zero
    · exact levelCut_zeroBorder hBorder a _ (fun h ↦ h.1 rfl)
    · obtain ⟨p, hp⟩ := ha
      exact fun hEq ↦ hp (congrFun hEq p)
  have hOne {a b : ℤ} (ha : ∃ p, levelCut f a p ≠ 0) (hb : ∃ p, levelCut f b p ≠ 0) : a = b := by
    obtain ⟨e, he⟩ := hCut a ha
    have hHit := (levelCut_signedLabel_characterization f e (hUnit e) a).resolve_left he
    have hz : e.signedLabel f ≠ 0 := hHit ▸ he
    have hUsed := hMin (levelCut f b) (levelCut_zeroBorder hBorder b) (hCut b hb)
      (fun e ↦ levelCut_signedLabel_characterization f e (hUnit e) b) e hz
    exact levelCut_support_disjoint f e (hUnit e) he hUsed
  by_cases hPos : ∃ p, 0 < f p
  · obtain ⟨p, hp⟩ := hPos
    have hCutOne : ∃ q, levelCut f 1 q ≠ 0 := ⟨p, by simp [levelCut, show 1 ≤ f p by omega]⟩
    left
    intro q
    have hLo : 0 ≤ f q := by
      by_contra! hn
      have hCutZero : ∃ s, levelCut f 0 s ≠ 0 := ⟨q, by simp [levelCut, hn.not_ge]⟩
      have h := hOne hCutOne hCutZero
      omega
    have hHi : f q ≤ 1 := by
      by_contra! hn
      have hCutTwo : ∃ s, levelCut f 2 s ≠ 0 := ⟨q, by simp [levelCut, show 2 ≤ f q by omega]⟩
      have h := hOne hCutOne hCutTwo
      omega
    omega
  · right
    intro q
    have hHi : f q ≤ 0 := le_of_not_gt (fun h ↦ hPos ⟨q, h⟩)
    have hLo : -1 ≤ f q := by
      by_contra! hn
      have hCutZero : ∃ s, levelCut f 0 s ≠ 0 :=
        ⟨q, by simp [levelCut, show ¬ 0 ≤ f q by omega]⟩
      have hCutNeg : ∃ s, levelCut f (-1) s ≠ 0 := ⟨q, by simp [levelCut, hn.not_ge]⟩
      have h := hOne hCutZero hCutNeg
      omega
    omega

/-- An ambiguity between local negative support and net slack requires
two labels whose difference is at least two. -/
theorem not_opposingAcuteTurns_of_unit_span {f : Vertex n → ℤ} {r : RhombusIndex n}
    (hSpan : ∀ p q, f p - f q ≤ 1) : ¬ OpposingAcuteTurns f r := by
  intro h
  have h₁ := hSpan (rhombusOppositeVertices r).1 (rhombusOppositeVertices r).2
  have h₂ := hSpan (rhombusOppositeVertices r).2 (rhombusOppositeVertices r).1
  rcases h with h | h <;>
    simp [RhombusCorner.negativeSupported, RhombusCorner.antipodalSupported, rhombusPerimeter] at h <;> omega

private theorem difference_bounds_of_binary {f : Vertex n → ℤ}
    (h : (∀ p, f p = 0 ∨ f p = 1) ∨ (∀ p, f p = 0 ∨ f p = -1)) (p q : Vertex n) :
    -1 ≤ f p - f q ∧ f p - f q ≤ 1 := by
  rcases h with h | h <;> have hp := h p <;> have hq := h q <;> omega

/-- A binary potential gives unit bounds on its directed edge differences. -/
theorem UnitTurnPattern.of_binary {f : Vertex n → ℤ} (r : RhombusIndex n)
    (h : (∀ p, f p = 0 ∨ f p = 1) ∨ (∀ p, f p = 0 ∨ f p = -1)) : UnitTurnPattern f r := by
  have hBound := difference_bounds_of_binary h
  let hP := rhombusSharedVertices r
  let hQ := rhombusOppositeVertices r
  constructor
  · intro k
    fin_cases k
    · simpa [rhombusPerimeter, hP, hQ] using hBound hQ.2 hP.1
    · simpa [rhombusPerimeter, hP, hQ] using hBound hP.2 hQ.2
    · simpa [rhombusPerimeter, hP, hQ] using hBound hQ.1 hP.2
    · simpa [rhombusPerimeter, hP, hQ] using hBound hP.1 hQ.1
  · simpa [rhombusDiagonal, hP] using hBound hP.2 hP.1

/-- A genuine binary potential lowers the slack exactly when it contains
a negative contribution at the rhombus. -/
theorem intRhombusSlack_lt_zero_iff_of_binary {f : Vertex n → ℤ} (r : RhombusIndex n)
    (h : (∀ p, f p = 0 ∨ f p = 1) ∨ (∀ p, f p = 0 ∨ f p = -1)) :
    intRhombusSlack r f < 0 ↔ ∃ c : RhombusCorner, c.negativeSupported f r := by
  have hNo := not_opposingAcuteTurns_of_unit_span (r := r) (fun p q ↦ (difference_bounds_of_binary h p q).2)
  rw [intRhombusSlack_lt_zero_iff_negative_without_opposed (UnitTurnPattern.of_binary r h)]
  exact and_iff_left hNo

end QtSelection.LR.Hive.Fulton
