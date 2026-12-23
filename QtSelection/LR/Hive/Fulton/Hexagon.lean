import QtSelection.LR.Hive.Saturation.Flatspace

/-!
# The hexagon identities for hive slacks

Six unit rhombi meet along the radial edges at an interior lattice vertex.
Two adjacent radial slacks have the same sum as the opposite pair. This
is the local hexagon equality in Bürgisser and Ikenmeyer, equation (3.1).
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation

/-- The hexagon around `(j+1,i+1)` in the native hive chart. -/
structure UnitHexagon (n : ℕ) where
  j : ℕ
  i : ℕ
  j_lt_i : j < i
  i_add_two_le : i + 2 ≤ n

namespace UnitHexagon

variable {n : ℕ}

def center (H : UnitHexagon n) : Vertex n :=
  Vertex.chart n (H.j + 1) (H.i + 1) (by have := H.j_lt_i; omega) (by have := H.i_add_two_le; omega)

/-- The six rim vertices, in the cyclic order of the grid directions. -/
def rim (H : UnitHexagon n) : Fin 6 → Vertex n := by
  have hj := H.j_lt_i
  have hi := H.i_add_two_le
  exact ![Vertex.chart n (H.j + 2) (H.i + 1) (by omega) (by omega),
    Vertex.chart n (H.j + 2) (H.i + 2) (by omega) hi,
    Vertex.chart n (H.j + 1) (H.i + 2) (by omega) hi,
    Vertex.chart n H.j (H.i + 1) (by omega) (by omega),
    Vertex.chart n H.j H.i (by omega) (by omega),
    Vertex.chart n (H.j + 1) H.i (by omega) (by omega)]

/-- Radial rhombi whose short edges connect the center and a rim vertex. -/
def radial (H : UnitHexagon n) : Fin 6 → RhombusIndex n := by
  have hj := H.j_lt_i
  have hi := H.i_add_two_le
  exact ![.inr (.inr ⟨Vertex.chart n (H.j + 1) H.i (by omega) (by omega), hi⟩),
    .inl ⟨(⟨H.j + 1, by omega⟩, ⟨H.i + 1, by omega⟩), by change H.j + 1 < H.i + 1; omega⟩,
    .inr (.inl ⟨(⟨H.j, by omega⟩, ⟨H.i + 1, by omega⟩), by change H.j < H.i + 1; omega⟩),
    .inr (.inr ⟨Vertex.chart n H.j H.i hj.le (by omega), hi⟩),
    .inl ⟨(⟨H.j, by omega⟩, ⟨H.i, by omega⟩), hj⟩,
    .inr (.inl ⟨(⟨H.j, by omega⟩, ⟨H.i, by omega⟩), hj⟩)]

theorem radial_shared_vertices (H : UnitHexagon n) (k : Fin 6) :
    rhombusSharedVertices (H.radial k) = (H.center, H.rim k) ∨
      rhombusSharedVertices (H.radial k) = (H.rim k, H.center) := by
  fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem radial_opposite_vertices (H : UnitHexagon n) (k : Fin 6) :
    rhombusOppositeVertices (H.radial k) = (H.rim (k - 1), H.rim (k + 1)) ∨
      rhombusOppositeVertices (H.radial k) = (H.rim (k + 1), H.rim (k - 1)) := by
  fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- Every interior grid vertex is the center of a unit hexagon. -/
theorem exists_center_of_isInterior {p : Vertex n} (hp : IsInterior p) : ∃ H : UnitHexagon n, H.center = p := by
  rcases p with ⟨⟨j, i⟩, hji⟩
  obtain ⟨hj, hlt, hi⟩ := hp
  have hjPos : 0 < (j : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hj (Fin.ext h))
  have hiLt : (i : ℕ) < n := by
    exact lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h ↦ hi (Fin.ext h))
  have hjiLt : (j : ℕ) < i := hlt
  refine ⟨⟨(j : ℕ) - 1, (i : ℕ) - 1, by omega, by omega⟩, ?_⟩
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · change (j : ℕ) - 1 + 1 = j
    omega
  · change (i : ℕ) - 1 + 1 = i
    omega

/-- The center and radial endpoint are the two obtuse corners, and the
neighboring rim vertices are the acute corners. -/
theorem radial_slack (H : UnitHexagon n) (f : Vertex n → ℝ) (k : Fin 6) :
    rhombusSlack (H.radial k) f =
      f H.center + f (H.rim k) - (f (H.rim (k - 1)) + f (H.rim (k + 1))) := by
  rw [rhombusSlack_eq_cornerLabels]
  have hOpposite : rhombusOppositeVertices (H.radial k) = (H.rim (k - 1), H.rim (k + 1)) ∨
      rhombusOppositeVertices (H.radial k) = (H.rim (k + 1), H.rim (k - 1)) := by
    fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases H.radial_shared_vertices k with he | he <;> rcases hOpposite with ho | ho <;> rw [he, ho] <;> ring

/-- Opposite two-rhombus trapezoids in a unit hexagon have equal total slack. -/
theorem opposite_slack_sums (H : UnitHexagon n) (f : Vertex n → ℝ) (k : Fin 6) :
    rhombusSlack (H.radial k) f + rhombusSlack (H.radial (k + 1)) f =
      rhombusSlack (H.radial (k + 3)) f + rhombusSlack (H.radial (k + 4)) f := by
  simp only [radial_slack]
  have hBack : ∀ k : Fin 6, k + 1 - 1 = k := by decide
  have hNext : ∀ k : Fin 6, k + 1 + 1 = k + 2 := by decide
  have hThirdBack : ∀ k : Fin 6, k + 3 - 1 = k + 2 := by decide
  have hThirdNext : ∀ k : Fin 6, k + 3 + 1 = k + 4 := by decide
  have hFourthBack : ∀ k : Fin 6, k + 4 - 1 = k + 3 := by decide
  have hFourthNext : ∀ k : Fin 6, k + 4 + 1 = k - 1 := by decide
  rw [hBack, hNext, hThirdBack, hThirdNext, hFourthBack, hFourthNext]
  ring

/-- The flatness propagation used in the minimum-cycle argument. -/
theorem opposite_flat_of_flat_pair (H : UnitHexagon n) {f : Vertex n → ℝ}
    (hf : RhombusConcave f) (k : Fin 6)
    (h₀ : rhombusSlack (H.radial k) f = 0) (h₁ : rhombusSlack (H.radial (k + 1)) f = 0) :
    rhombusSlack (H.radial (k + 3)) f = 0 ∧ rhombusSlack (H.radial (k + 4)) f = 0 := by
  have hPos := (rhombusConcave_iff_nonneg_rhombusSlack f).mp hf
  have hSum := H.opposite_slack_sums f k
  rw [h₀, h₁, add_zero] at hSum
  have hA := hPos (H.radial (k + 3))
  have hB := hPos (H.radial (k + 4))
  constructor <;> linarith only [hSum, hA, hB]

end UnitHexagon

end QtSelection.LR.Hive.Fulton
