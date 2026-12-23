import QtSelection.LR.Hive.Fulton.PreservingExistence
import QtSelection.LR.Hive.Fulton.Shortcut

/-!
# Fulton's multiplicity-one theorem

A distinct real hive gives a feasible inward variation at the unique
integer hive. Its flat-preserving cycle gives a second integer hive by
passing to a shortest preserving cycle. Therefore integer multiplicity
one forces real-fibre uniqueness, and uniqueness is invariant under
positive dilation.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation

variable {n : ℕ}

/-- The local-to-global cycle construction required for a fixed rank. -/
def InwardVariationsHavePreservingCycle (n : ℕ) : Prop :=
  ∀ {base v : Vertex n → ℝ}, RhombusConcave base →
    (∀ x, ¬ IsInterior x → v x = 0) → (∃ x, v x < 0) →
    (∀ r, rhombusSlack r base = 0 → 0 ≤ rhombusSlack r v) →
    ∃ (a : TurnVertex n) (p : (turnGraph n).Walk a a), p.IsCycle ∧
      ∀ r, rhombusSlack r base = 0 → 0 ≤ intRhombusSlack r (cyclePotential p)

/-- The existence of a preserving cycle for every feasible inward
variation implies uniqueness in the real fibre of a unique integer hive. -/
theorem realFibre_subsingleton_of_integerFibre_subsingleton_of_preserving_cycle_exists
    (hCycle : InwardVariationsHavePreservingCycle n) {b : HiveBoundary n ℤ}
    (h : Fibre b) (hOnly : Subsingleton (Fibre b)) : Subsingleton (Fibre (realBoundary b)) := by
  have hUnique (g : Fibre (realBoundary b)) : g = integerFibreToReal h := by
    by_contra hne
    obtain ⟨hBorder, hNegative, hFeasible⟩ := distinct_realHive_direction h hOnly g hne
    have hFound := hCycle (integerFibreToReal h).val.rhombusConcave hBorder hNegative hFeasible
    have hCast : (integerFibreToReal h).val.val = fun x ↦ (h.val.val x : ℝ) :=
      funext (integerFibreToReal_apply h)
    rw [hCast] at hFound
    obtain ⟨g', hg'⟩ := exists_second_integerHive_of_flat_preserving_cycle h hFound
    exact hg' (hOnly.elim g' h)
  exact ⟨fun g g' ↦ (hUnique g).trans (hUnique g').symm⟩

/-- A hive multiplicity of one remains one at every positive dilation
whenever feasible inward variations admit preserving cycles. -/
theorem count_dilation_eq_one_of_count_eq_one_of_preserving_cycle_exists
    (hCycle : InwardVariationsHavePreservingCycle n) {b : HiveBoundary n ℤ}
    (hb : count b = 1) {d : ℕ} (hd : 0 < d) : count (d • b) = 1 := by
  rw [count_eq_natCard, Nat.card_eq_one_iff_unique] at hb
  obtain ⟨h⟩ := hb.2
  exact count_dilation_eq_one_of_unique_realFibre ⟨integerFibreToReal h⟩
    (realFibre_subsingleton_of_integerFibre_subsingleton_of_preserving_cycle_exists hCycle h hb.1) hd

/-- Under the preserving-cycle theorem, a single normalized real hive
is equivalent to integer multiplicity one at the same boundary. -/
theorem existsUnique_realHive_iff_count_eq_one_of_preserving_cycle_exists
    (hCycle : InwardVariationsHavePreservingCycle n) (b : HiveBoundary n ℤ) :
    (∃! h : Hive n ℝ, boundary h = realBoundary b) ↔ count b = 1 := by
  rw [existsUnique_realHive_iff_count_dilations_eq_one]
  exact ⟨fun h ↦ by simpa only [one_nsmul] using h 1 Nat.one_pos,
    fun h _ hd ↦ count_dilation_eq_one_of_count_eq_one_of_preserving_cycle_exists hCycle h hd⟩

/-- Every feasible inward variation has a flat-preserving simple cycle. -/
theorem inwardVariationsHavePreservingCycle (n : ℕ) : InwardVariationsHavePreservingCycle n := by
  intro base v hh hBorder hNegative hFeasible
  exact exists_flat_preserving_cycle_of_negative_direction hh hBorder hNegative hFeasible

/-- An integer hive that is unique in its fibre is also the unique real
hive over the same boundary. -/
theorem subsingleton_realFibre_of_subsingleton_integerFibre {b : HiveBoundary n ℤ}
    (h : Fibre b) (hOnly : Subsingleton (Fibre b)) : Subsingleton (Fibre (realBoundary b)) :=
  realFibre_subsingleton_of_integerFibre_subsingleton_of_preserving_cycle_exists
    (inwardVariationsHavePreservingCycle n) h hOnly

/-- An integer hive count of one stays one under every positive dilation. -/
theorem count_dilation_eq_one_of_count_eq_one {b : HiveBoundary n ℤ}
    (hb : count b = 1) {d : ℕ} (hd : 0 < d) : count (d • b) = 1 :=
  count_dilation_eq_one_of_count_eq_one_of_preserving_cycle_exists (inwardVariationsHavePreservingCycle n) hb hd

/-- A boundary of integer hive count one has a unique normalized real hive. -/
theorem existsUnique_realHive_iff_count_eq_one (b : HiveBoundary n ℤ) :
    (∃! h : Hive n ℝ, boundary h = realBoundary b) ↔ count b = 1 :=
  existsUnique_realHive_iff_count_eq_one_of_preserving_cycle_exists (inwardVariationsHavePreservingCycle n) b

end QtSelection.LR.Hive.Fulton

namespace QtSelection.LR

/-- The coefficient form of the reduction to preserving-cycle
existence. The finite hive rank is taken large enough for all three
diagrams; stretching retains their column lengths. -/
theorem coefficient_stretch_eq_one_of_preserving_cycle_exists
    (hCycle : ∀ n, Hive.Fulton.InwardVariationsHavePreservingCycle n)
    {d : ℕ} (hd : 0 < d) {lam mu nu : YoungDiagram}
    (h : coefficient lam mu nu = 1) :
    coefficient (stretch d lam) (stretch d mu) (stretch d nu) = 1 := by
  let n := max (lam.colLen 0) (max (mu.colLen 0) (nu.colLen 0))
  have hlam : lam.colLen 0 ≤ n := Nat.le_max_left _ _
  have hmu : mu.colLen 0 ≤ n := (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hnu : nu.colLen 0 ≤ n := (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
  have hHeight (p : YoungDiagram) : (stretch d p).colLen 0 = p.colLen 0 := by
    simpa using (colLen_stretch_block (n := d) (j := 0) (e := 0) p hd)
  rw [coefficient_eq_hive_count (n := n) (by rwa [hHeight]) (by rwa [hHeight]) (by rwa [hHeight]),
    shapeBoundary_stretch]
  apply Hive.Fulton.count_dilation_eq_one_of_count_eq_one_of_preserving_cycle_exists (hCycle n) _ hd
  rwa [← coefficient_eq_hive_count hlam hmu hnu]

/-- Fulton's multiplicity-one theorem for Littlewood–Richardson
coefficients. -/
theorem coefficient_stretch_eq_one {d : ℕ} (hd : 0 < d) {lam mu nu : YoungDiagram}
    (h : coefficient lam mu nu = 1) :
    coefficient (stretch d lam) (stretch d mu) (stretch d nu) = 1 :=
  coefficient_stretch_eq_one_of_preserving_cycle_exists Hive.Fulton.inwardVariationsHavePreservingCycle hd h

/-- Positive stretching preserves and reflects multiplicity one. -/
theorem coefficient_stretch_eq_one_iff {d : ℕ} (hd : 0 < d) {lam mu nu : YoungDiagram} :
    coefficient (stretch d lam) (stretch d mu) (stretch d nu) = 1 ↔ coefficient lam mu nu = 1 := by
  constructor
  · intro hs
    have hPos := (coefficient_stretch_pos_iff hd lam mu nu).mp (by rw [hs]; exact Nat.one_pos)
    exact coefficient_eq_one_of_stretch hd hPos hs
  · exact coefficient_stretch_eq_one hd

/-- Multiplicity one is equivalent to uniqueness of the normalized real
hive at any rank accommodating the three diagrams. -/
theorem coefficient_eq_one_iff_existsUnique_realHive {n : ℕ} {lam mu nu : YoungDiagram}
    (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) (hnu : nu.colLen 0 ≤ n) :
    coefficient lam mu nu = 1 ↔
      ∃! h : Hive n ℝ, Hive.boundary h = Hive.realBoundary (Hive.shapeBoundary n lam mu nu) := by
  rw [coefficient_eq_hive_count hlam hmu hnu]
  exact (Hive.Fulton.existsUnique_realHive_iff_count_eq_one _).symm

end QtSelection.LR
