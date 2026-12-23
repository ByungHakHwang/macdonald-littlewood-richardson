import QtSelection.LR.Hive.Fulton.Bridge

/-!
# The largest integral hive at a multiplicity-one boundary

The positive-objective part of Buch's proof applies to every strictly
positive generic weighting. If the integer fibre is a singleton, these
maximizers all give the same hive. Enlarging any one vertex weight shows
that this hive dominates every real hive at each vertex.
-/

namespace QtSelection.LR.Hive.Fulton

open Cone Saturation

variable {n : ℕ}

private theorem vertexFunctional_add_smul_weight (w u f : Vertex n → ℝ) (t : ℝ) :
    vertexFunctional (w + t • u) f = vertexFunctional w f + t * vertexFunctional u f := by
  simp only [vertexFunctional_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

private theorem exists_shift_hasUniqueMaximizers {w : Vertex n → ℝ}
    (hAvoid : ∀ S : Finset (RhombusIndex n), fixedDirectionSpace S ≠ ⊥ →
      ∃ v ∈ fixedDirectionSpace S, vertexFunctional w v ≠ 0)
    (u : Vertex n → ℝ) (lower : ℝ) :
    ∃ t : ℝ, lower < t ∧ HasUniqueMaximizers (w + t • u) := by
  let κ := {S : Finset (RhombusIndex n) // fixedDirectionSpace S ≠ ⊥}
  have hEach (S : κ) : ∃ v ∈ fixedDirectionSpace S.val, vertexFunctional w v ≠ 0 := hAvoid S.val S.property
  choose v hv hvne using hEach
  let bad (S : κ) : ℝ := -vertexFunctional w (v S) / vertexFunctional u (v S)
  obtain ⟨t, ht, htBad⟩ := (Set.Ioi_infinite lower).exists_notMem_finite (Set.finite_range bad)
  refine ⟨t, ht, existsUnique_maximum_of_avoids_fixedDirections _ ?_⟩
  intro S hS
  let i : κ := ⟨S, hS⟩
  refine ⟨v i, hv i, ?_⟩
  rw [vertexFunctional_add_smul_weight]
  intro h
  by_cases hi : vertexFunctional u (v i) = 0
  · simp only [hi, mul_zero, add_zero] at h
    exact hvne i h
  · apply htBad
    refine ⟨i, ?_⟩
    change -vertexFunctional w (v i) / vertexFunctional u (v i) = t
    apply (div_eq_iff hi).mpr
    linarith only [h]

/-- Every strictly positive weighting that is unique on all real fibres
has an integral maximum over an integral boundary. -/
theorem maximizingLabels_mem_integralLabels_of_positive {w : Vertex n → ℝ}
    (hw : ∀ p, 0 < w p) (hUnique : HasUniqueMaximizers w)
    {b : HiveBoundary n ℤ} (hb : Nonempty (Fibre (realBoundary b))) :
    maximizingLabels hUnique ⟨realBoundary b, hb⟩ ∈ integralLabels n :=
  maximizingLabels_mem_integralLabels_of_regular_smallTiles smallTiles_of_regular_of_no_increasable
    hw hUnique hb

/-- If the integral fibre has a unique point, that hive dominates every
point of the real fibre coordinate by coordinate. -/
theorem integerHive_dominates_realFibre_of_subsingleton {b : HiveBoundary n ℤ}
    (h : Fibre b) (hOnly : Subsingleton (Fibre b)) (g : Fibre (realBoundary b)) (p : Vertex n) :
    g.val.val p ≤ (h.val.val p : ℝ) := by
  classical
  let f : Vertex n → ℝ := fun q ↦ (h.val.val q : ℝ)
  let difference := g.val.val - f
  by_contra! hp
  have hp' : 0 < difference p := sub_pos.mpr hp
  obtain ⟨w, hw, hAvoid⟩ := exists_positive_weights_avoiding_fixedDirections n
  let u := vertexIndicator {p}
  have hEval : vertexFunctional u difference = difference p := by
    simp [vertexFunctional_apply, u, vertexIndicator, ite_mul]
  let lower := max 0 (-vertexFunctional w difference / difference p)
  obtain ⟨t, ht, hUnique⟩ := exists_shift_hasUniqueMaximizers hAvoid u lower
  have htPos : 0 < t := (le_max_left _ _).trans_lt ht
  have hLarge : -vertexFunctional w difference < t * difference p :=
    (div_lt_iff₀ hp').mp ((le_max_right _ _).trans_lt ht)
  have hPositive (q : Vertex n) : 0 < (w + t • u) q := by
    change 0 < w q + t * u q
    have hu : 0 ≤ u q := by simp [u, vertexIndicator]; split_ifs <;> norm_num
    exact add_pos_of_pos_of_nonneg (hw q) (mul_nonneg htPos.le hu)
  let hb : Nonempty (Fibre (realBoundary b)) := ⟨g⟩
  let best := Classical.choose (hUnique _ hb)
  have hInt : best.val.val ∈ integralLabels n := maximizingLabels_mem_integralLabels_of_positive
    hPositive hUnique hb
  obtain ⟨bestInt, hBest⟩ := exists_integerFibre_labels_eq_of_integralLabels best hInt
  have hf : f = best.val.val := by
    funext q
    have hq := hBest q
    rw [hOnly.elim bestInt h] at hq
    exact hq
  have hLe := (Classical.choose_spec (hUnique _ hb)).1 g
  change vertexFunctional (w + t • u) g.val.val ≤ vertexFunctional (w + t • u) best.val.val at hLe
  rw [← hf, ← sub_nonpos, ← map_sub] at hLe
  change vertexFunctional (w + t • u) difference ≤ 0 at hLe
  rw [vertexFunctional_add_smul_weight, hEval] at hLe
  linarith only [hLarge, hLe]

end QtSelection.LR.Hive.Fulton
