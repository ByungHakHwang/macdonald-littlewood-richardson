import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Local propagation at a balanced measure vertex

Around a vertex, the three positive directions are separated by 120
degrees, and the three negative directions are their opposites. The
root-edge argument uses two turns: a turn within one sign whose incoming
edge has a missing opposite, and a straight turn with a missing neighbor
of the indicated sign. Balance determines the density change at either turn.
-/

namespace QtSelection.LR.Hive.Measure

variable {ι : Type*}

/-- One of the two half-edges of a direction incident to a vertex. -/
abbrev VertexHalfEdge (ι : Type*) := Bool × ι

namespace VertexHalfEdge

/-- Two turns across a vertex on which density propagates monotonically. -/
def Transfers (weight : VertexHalfEdge ι → ℝ) (e f : VertexHalfEdge ι) : Prop :=
  (e.1 = f.1 ∧ e.2 ≠ f.2 ∧ weight (!e.1, e.2) = 0) ∨
  (e.1 ≠ f.1 ∧ e.2 = f.2 ∧ ∃ j ≠ e.2, weight (e.1, j) = 0)

/-- The flux through a vertex is the same in all three directions. -/
def Balanced (weight : VertexHalfEdge ι → ℝ) : Prop :=
  ∀ i j, weight (true, i) - weight (false, i) = weight (true, j) - weight (false, j)

private theorem flux_eq_of_sign {weight : VertexHalfEdge ι → ℝ} (h : Balanced weight)
    (s : Bool) (i j : ι) : weight (s, i) - weight (!s, i) = weight (s, j) - weight (!s, j) := by
  cases s
  · exact neg_injective (by simpa only [Bool.not_false, neg_sub] using h i j)
  · exact h i j

theorem Transfers.of_support_subset {w v : VertexHalfEdge ι → ℝ} {e f : VertexHalfEdge ι}
    (h : Transfers w e f) (hSupport : ∀ a, w a = 0 → v a = 0) : Transfers v e f := by
  rcases h with ⟨hSign, hDir, hZero⟩ | ⟨hSign, hDir, j, hj, hZero⟩
  · exact Or.inl ⟨hSign, hDir, hSupport _ hZero⟩
  · exact Or.inr ⟨hSign, hDir, j, hj, hSupport _ hZero⟩

private theorem ne_sign_eq_not {s t : Bool} (h : s ≠ t) : t = !s := by
  cases s <;> cases t <;> simp_all

/-- The density after a transfer is the incoming density plus the density
on a second incoming half-edge. Both incoming half-edges transfer to the
same outgoing half-edge. -/
theorem Transfers.exists_additive_predecessor {weight : VertexHalfEdge ι → ℝ}
    {e f : VertexHalfEdge ι} (h : Transfers weight e f) (hBalance : Balanced weight) :
    ∃ g : VertexHalfEdge ι, Transfers weight g f ∧ g.1 ≠ e.1 ∧ g.2 ≠ e.2 ∧
      weight f = weight e + weight g := by
  rcases e with ⟨s, i⟩
  rcases f with ⟨t, j⟩
  rcases h with ⟨hSign, hDir, hZero⟩ | ⟨hSign, hDir, k, hk, hZero⟩
  · change s = t at hSign
    subst t
    have hOpposite : (!s) ≠ s := by cases s <;> decide
    refine ⟨(!s, j), Or.inr ⟨hOpposite, rfl, i, hDir, hZero⟩,
      hOpposite, Ne.symm hDir, ?_⟩
    have hFlux := flux_eq_of_sign hBalance s i j
    change weight (!s, i) = 0 at hZero
    rw [hZero] at hFlux
    linarith only [hFlux]
  · change i = j at hDir
    subst j
    have hSign' : t = !s := ne_sign_eq_not hSign
    subst t
    have hMissing : weight (!(!s), k) = 0 := by simpa only [Bool.not_not] using hZero
    have hOpposite : (!s) ≠ s := by cases s <;> decide
    refine ⟨(!s, k), Or.inl ⟨rfl, hk, hMissing⟩, hOpposite, hk, ?_⟩
    have hFlux := flux_eq_of_sign hBalance s i k
    change weight (s, k) = 0 at hZero
    rw [hZero] at hFlux
    linarith only [hFlux]

/-- Every turn in the descendant relation is monotone for a nonnegative
balanced density. -/
theorem Transfers.le {weight : VertexHalfEdge ι → ℝ} {e f : VertexHalfEdge ι}
    (h : Transfers weight e f) (hBalance : Balanced weight) (hPos : ∀ a, 0 ≤ weight a) :
    weight e ≤ weight f := by
  obtain ⟨g, _, _, _, hSum⟩ := h.exists_additive_predecessor hBalance
  rw [hSum]
  exact le_add_of_nonneg_right (hPos g)

/-- A transfer at equal density is reversible. -/
theorem Transfers.reverse_of_eq {weight : VertexHalfEdge ι → ℝ} {e f : VertexHalfEdge ι}
    (h : Transfers weight e f) (hBalance : Balanced weight) (hEq : weight e = weight f) :
    Transfers weight f e := by
  rcases e with ⟨s, i⟩
  rcases f with ⟨t, j⟩
  rcases h with ⟨hSign, hDir, hZero⟩ | ⟨hSign, hDir, k, hk, hZero⟩
  · change s = t at hSign
    subst t
    refine Or.inl ⟨rfl, Ne.symm hDir, ?_⟩
    have hFlux := flux_eq_of_sign hBalance s i j
    change weight (!s, i) = 0 at hZero
    rw [hZero, hEq] at hFlux
    linarith only [hFlux]
  · change i = j at hDir
    subst j
    have hSign' : t = !s := ne_sign_eq_not hSign
    subst t
    refine Or.inr ⟨Ne.symm hSign, rfl, k, hk, ?_⟩
    have hFlux := flux_eq_of_sign hBalance s i k
    change weight (s, k) = 0 at hZero
    rw [hZero, hEq] at hFlux
    linarith only [hFlux]

end VertexHalfEdge

end QtSelection.LR.Hive.Measure
