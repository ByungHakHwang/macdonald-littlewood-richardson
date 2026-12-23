import QtSelection.LR.Hive.Measure.LocalAdditionUniqueness
import QtSelection.LR.Hive.Measure.RadialMeasure

/-!
# Radial support at transfer vertices

The six signed half-edges give a finite test for the incidences needed by
a transfer path. At a flat radial rhombus, a transfer path through the
center contains a neighboring rim vertex. At an addition endpoint the
same property follows from positivity on the four remaining spokes.
-/

namespace QtSelection.LR.Hive.Measure.VertexHalfEdge

open Fulton.UnitHexagon Saturation

/-- Two radial indices are separated by one sector. -/
abbrev RadialAdjacent (k p : Fin 6) : Prop := k = p + 1 ∨ k = p - 1

private theorem same_sign_covers_zero (p q k : Fin 6)
    (hSign : (radialHalfEdge p).1 = (radialHalfEdge q).1)
    (hDir : (radialHalfEdge p).2 ≠ (radialHalfEdge q).2)
    (hk : (radialHalfEdge k).1 ≠ (radialHalfEdge p).1) :
    RadialAdjacent k p ∨ RadialAdjacent k q := by
  decide +revert

private theorem opposite_covers_zero (p q k : Fin 6)
    (hSign : (radialHalfEdge p).1 ≠ (radialHalfEdge q).1)
    (hDir : (radialHalfEdge p).2 = (radialHalfEdge q).2)
    (hp : k ≠ p) (hq : k ≠ q) : RadialAdjacent k p ∨ RadialAdjacent k q := by
  decide +revert

private theorem sameSign_or_opposite_or_adjacent (p k : Fin 6) :
    (radialHalfEdge k).1 = (radialHalfEdge p).1 ∨ k = p + 3 ∨ RadialAdjacent k p := by
  decide +revert

private theorem not_adjacent_of_sameSign (p q : Fin 6)
    (h : (radialHalfEdge p).1 = (radialHalfEdge q).1) : ¬ RadialAdjacent p q := by
  decide +revert

private theorem not_adjacent_of_sameDir (p q : Fin 6)
    (h : (radialHalfEdge p).2 = (radialHalfEdge q).2) : ¬ RadialAdjacent p q := by
  decide +revert

private theorem positive_sameSign {w : VertexHalfEdge EdgeOrientation → ℝ}
    (hBalance : Balanced w) (hNonneg : ∀ e, 0 ≤ w e) {a : VertexHalfEdge EdgeOrientation}
    (hPos : 0 < w a) (hZero : w (!a.1, a.2) = 0) (e : EdgeOrientation) : 0 < w (a.1, e) := by
  rcases a with ⟨s, d⟩
  have hFlux := hBalance d e
  have hOther := hNonneg (!s, e)
  cases s <;> simp only [Bool.not_false, Bool.not_true] at hZero hOther ⊢ <;>
    linarith only [hFlux, hPos, hZero, hOther]

/-- A transfer between radial half-edges never uses consecutive spokes. -/
theorem not_radialAdjacent_of_transfer {w : VertexHalfEdge EdgeOrientation → ℝ} {p q : Fin 6}
    (h : Transfers w (radialHalfEdge p) (radialHalfEdge q)) : ¬ RadialAdjacent p q := by
  rcases h with ⟨hSign, _, _⟩ | ⟨_, hDir, _⟩
  · exact not_adjacent_of_sameSign p q hSign
  · exact not_adjacent_of_sameDir p q hDir

/-- A flat radial rhombus at a transfer vertex has a path spoke in one
of its two neighboring sectors. -/
theorem radial_adjacent_of_zero_of_transfer {w : VertexHalfEdge EdgeOrientation → ℝ}
    (hBalance : Balanced w) (hNonneg : ∀ e, 0 ≤ w e) {p q k : Fin 6}
    (hp : 0 < w (radialHalfEdge p)) (hq : 0 < w (radialHalfEdge q))
    (hTransfer : Transfers w (radialHalfEdge p) (radialHalfEdge q))
    (hk : w (radialHalfEdge k) = 0) : RadialAdjacent k p ∨ RadialAdjacent k q := by
  rcases hTransfer with ⟨hSign, hDir, hZero⟩ | ⟨hSign, hDir, _⟩
  · apply same_sign_covers_zero p q k hSign hDir
    intro hOther
    have hPos := positive_sameSign hBalance hNonneg hp hZero (radialHalfEdge k).2
    rw [← hOther] at hPos
    exact hPos.ne' hk
  · exact opposite_covers_zero p q k hSign hDir
      (fun h ↦ hp.ne' (h ▸ hk)) (fun h ↦ hq.ne' (h ▸ hk))

/-- The path spoke at a binary addition endpoint neighbors every flat
radial rhombus. -/
theorem radial_adjacent_of_zero_of_addition {w : VertexHalfEdge EdgeOrientation → ℝ}
    (hBalance : Balanced w) (hNonneg : ∀ e, 0 ≤ w e) {a b : VertexHalfEdge EdgeOrientation}
    {p k : Fin 6} (ha : Transfers w a (radialHalfEdge p)) (hb : Transfers w b (radialHalfEdge p))
    (haPos : 0 < w a) (hbPos : 0 < w b) (hOpposite : a.1 ≠ b.1)
    (hk : w (radialHalfEdge k) = 0) : RadialAdjacent k p := by
  obtain ⟨hOpp, hSame⟩ := addition_target_positive hBalance hNonneg ha hb hOpposite haPos hbPos
  rcases sameSign_or_opposite_or_adjacent p k with h | h | h
  · have hPos := hSame (radialHalfEdge k).2
    rw [← h] at hPos
    exact (hPos.ne' hk).elim
  · rw [h, radialHalfEdge_opposite] at hk
    exact (hOpp.ne' hk).elim
  · exact h

end QtSelection.LR.Hive.Measure.VertexHalfEdge

namespace QtSelection.LR.Hive.Fulton.UnitHexagon

open Measure Measure.VertexHalfEdge Saturation

variable {n : ℕ}

end QtSelection.LR.Hive.Fulton.UnitHexagon
