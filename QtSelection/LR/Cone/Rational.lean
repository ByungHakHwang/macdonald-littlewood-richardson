import QtSelection.LR.Cone
import QtSelection.LR.Hive.Real
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Rational points of the positive hive boundary cone

At a rational boundary, the real hive fibre is nonempty exactly when a
rational hive fibre is nonempty. A rational-linear retraction preserves the
finitely many nonnegative slacks and fixes all rational boundary differences.
-/

namespace QtSelection.LR.Cone

/-- Cast all three rational boundary lists into the reals. -/
def rationalBoundaryCast {n : ℕ} (b : HiveBoundary n ℚ) : HiveBoundary n ℝ :=
  (fun i => b.1 i, fun i => b.2.1 i, fun i => b.2.2 i)

variable {n : ℕ}

private theorem ratLinearMap_apply_cast (p : ℝ →ₗ[ℚ] ℚ) (hp : p 1 = 1) (x : ℚ) :
    p (x : ℝ) = x := by
  have h := map_smul p x (1 : ℝ)
  simpa [Rat.smul_def, hp] using h

private theorem rhombi_map_of_nonnegative {f : Vertex n → ℝ}
    (p : ℝ →ₗ[ℚ] ℚ) (h : ∀ i, 0 ≤ p (hiveConstraint n i f)) :
    RhombusConcave (fun v => p (f v)) := by
  have carry (i : HiveConstraint n) (a b c d : Vertex n)
      (hi : hiveConstraint n i f = f a + f b - (f c + f d)) :
      p (f c) + p (f d) ≤ p (f a) + p (f b) := by
    have h' := h i
    rw [hi, map_sub, map_add, map_add, sub_nonneg] at h'
    exact h'
  refine ⟨?_, ?_, ?_⟩
  · intro j i hj hi
    exact carry (.inr (.inl ⟨(⟨j, by omega⟩, ⟨i, hi⟩), hj⟩)) _ _ _ _ rfl
  · intro j i hj hi
    exact carry (.inr (.inr (.inl ⟨(⟨j, by omega⟩, ⟨i, hi⟩), hj⟩))) _ _ _ _ rfl
  · intro j i hj hi
    exact carry (.inr (.inr (.inr (.inl ⟨Vertex.chart n j i hj (by omega), hi⟩)))) _ _ _ _ rfl

private theorem exists_ratMap_preserving_constraints {f : Vertex n → ℝ}
    (hf : f ∈ positiveHiveLabels n) (tests : Finset ℝ) (htests : ∀ x ∈ tests, 0 < x) :
    ∃ p : ℝ →ₗ[ℚ] ℚ, p 1 = 1 ∧ (∀ i, 0 ≤ p (hiveConstraint n i f)) ∧
      ∀ x ∈ tests, 0 < p x := by
  classical
  let _ := Fintype.ofFinite (HiveConstraint n)
  let slacks := ((Finset.univ : Finset (HiveConstraint n)).image
    fun i => hiveConstraint n i f).filter (fun x => 0 < x)
  obtain ⟨p, hp1, hpS⟩ := Hive.exists_rationalLinearMap_positive_on (slacks ∪ tests)
    (fun x hx => by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_filter.mp hx).2
      · exact htests x hx)
  refine ⟨p, hp1, ?_, fun x hx => hpS x (Finset.mem_union_right _ hx)⟩
  intro i
  rcases (hf i).eq_or_lt with h0 | hpos
  · rw [← h0, map_zero]
  · exact (hpS _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hpos⟩))).le

/-- Every point of the positive real boundary cone with rational coordinates has a rational hive
with that boundary. -/
theorem rationalFibre_nonempty_of_mem_positiveBoundary (b : HiveBoundary n ℚ)
    (hb : rationalBoundaryCast b ∈ positiveBoundary n) : Nonempty (Hive.Fibre b) := by
  obtain ⟨f, hf, hb⟩ := hb
  obtain ⟨p, hp1, hp, _⟩ := exists_ratMap_preserving_constraints hf ∅ (by simp)
  have hfix := ratLinearMap_apply_cast p hp1
  have h0 := (mem_positiveHiveLabels_iff.mp hf).1
  let g : Hive n ℚ := ⟨fun v => p (f v), by dsimp only; rw [h0, map_zero], rhombi_map_of_nonnegative p hp⟩
  refine ⟨⟨g, ?_⟩⟩
  apply Prod.ext
  · funext i
    have hi : f (Vertex.left n i.succ) - f (Vertex.left n i.castSucc) = (b.1 i : ℝ) :=
      congrArg (fun v : HiveBoundary n ℝ => v.1 i) hb
    rw [Hive.boundary_left]
    change p (f (Vertex.left n i.succ)) - p (f (Vertex.left n i.castSucc)) = b.1 i
    rw [← map_sub, hi, hfix]
  · apply Prod.ext
    · funext i
      have hi : f (Vertex.right n i.succ) - f (Vertex.right n i.castSucc) = (b.2.1 i : ℝ) :=
        congrArg (fun v : HiveBoundary n ℝ => v.2.1 i) hb
      rw [Hive.boundary_right]
      change p (f (Vertex.right n i.succ)) - p (f (Vertex.right n i.castSucc)) = b.2.1 i
      rw [← map_sub, hi, hfix]
    · funext i
      have hi : f (Vertex.diagonal n i.succ) - f (Vertex.diagonal n i.castSucc) = (b.2.2 i : ℝ) :=
        congrArg (fun v : HiveBoundary n ℝ => v.2.2 i) hb
      rw [Hive.boundary_diagonal]
      change p (f (Vertex.diagonal n i.succ)) - p (f (Vertex.diagonal n i.castSucc)) = b.2.2 i
      rw [← map_sub, hi, hfix]

/-- A rational boundary belongs to the positive real hive cone precisely when its rational hive
fibre is nonempty and its two input lists are nonnegative. -/
theorem rationalBoundaryCast_mem_positiveBoundary_iff (b : HiveBoundary n ℚ) :
    rationalBoundaryCast b ∈ positiveBoundary n ↔
      Nonempty (Hive.Fibre b) ∧ (∀ i, 0 ≤ b.1 i) ∧ (∀ i, 0 ≤ b.2.1 i) := by
  constructor
  · intro hb
    obtain ⟨_, hL, hR⟩ := mem_positiveBoundary_iff.mp hb
    refine ⟨rationalFibre_nonempty_of_mem_positiveBoundary b hb, ?_, ?_⟩
    · intro i
      exact Rat.cast_nonneg.mp (hL i)
    · intro i
      exact Rat.cast_nonneg.mp (hR i)
  · rintro ⟨⟨h⟩, hL, hR⟩
    refine mem_positiveBoundary_iff.mpr ⟨?_, ?_, ?_⟩
    · let g : Hive n ℝ := ⟨fun v => (h.val.val v : ℝ), by
          dsimp only
          exact_mod_cast h.val.apply_origin, ⟨?_, ?_, ?_⟩⟩
      case refine_1 => intro j i hj hi; dsimp only; exact_mod_cast h.val.rhombusConcave.1 j i hj hi
      case refine_2 => intro j i hj hi; dsimp only; exact_mod_cast h.val.rhombusConcave.2.1 j i hj hi
      case refine_3 => intro j i hj hi; dsimp only; exact_mod_cast h.val.rhombusConcave.2.2 j i hj hi
      refine ⟨⟨g, ?_⟩⟩
      apply Prod.ext
      · funext i
        have hi := congrArg (fun v : HiveBoundary n ℚ => v.1 i) h.property
        rw [Hive.boundary_left] at hi ⊢
        change (h.val.val (Vertex.left n i.succ) : ℝ) -
          (h.val.val (Vertex.left n i.castSucc) : ℝ) = (b.1 i : ℝ)
        exact_mod_cast hi
      · apply Prod.ext
        · funext i
          have hi := congrArg (fun v : HiveBoundary n ℚ => v.2.1 i) h.property
          rw [Hive.boundary_right] at hi ⊢
          change (h.val.val (Vertex.right n i.succ) : ℝ) -
            (h.val.val (Vertex.right n i.castSucc) : ℝ) = (b.2.1 i : ℝ)
          exact_mod_cast hi
        · funext i
          have hi := congrArg (fun v : HiveBoundary n ℚ => v.2.2 i) h.property
          rw [Hive.boundary_diagonal] at hi ⊢
          change (h.val.val (Vertex.diagonal n i.succ) : ℝ) -
            (h.val.val (Vertex.diagonal n i.castSucc) : ℝ) = (b.2.2 i : ℝ)
          exact_mod_cast hi
    · intro i
      exact Rat.cast_nonneg.mpr (hL i)
    · intro i
      exact Rat.cast_nonneg.mpr (hR i)

/-- A positive real hive has rational approximations preserving equality
of labels at any pair of vertices. -/
theorem exists_rationalHive_close_preserving_equalities {f : Vertex n → ℝ} (hf : f ∈ positiveHiveLabels n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : Hive n ℚ, (∀ i, 0 ≤ (Hive.boundary h).1 i) ∧
      (∀ i, 0 ≤ (Hive.boundary h).2.1 i) ∧
      (∀ v, |(h.val v : ℝ) - f v| < δ) ∧ ∀ v w, f v = f w → h.val v = h.val w := by
  classical
  let _ := Fintype.ofFinite (Vertex n)
  choose lo hlo hlo' using fun v : Vertex n => exists_rat_btwn (sub_lt_self (f v) hδ)
  choose hi hhi hhi' using fun v : Vertex n => exists_rat_btwn (lt_add_of_pos_right (f v) hδ)
  let lows := (Finset.univ : Finset (Vertex n)).image (fun v => f v - (lo v : ℝ))
  let highs := (Finset.univ : Finset (Vertex n)).image (fun v => (hi v : ℝ) - f v)
  have htests (x : ℝ) (hx : x ∈ lows ∪ highs) : 0 < x := by
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
      exact sub_pos.mpr (hlo' v)
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
      exact sub_pos.mpr (hhi v)
  obtain ⟨p, hp1, hp, hptest⟩ := exists_ratMap_preserving_constraints hf (lows ∪ highs) htests
  have hfix := ratLinearMap_apply_cast p hp1
  have h0 := (mem_positiveHiveLabels_iff.mp hf).1
  let h : Hive n ℚ :=
    ⟨fun v => p (f v), by dsimp only; rw [h0, map_zero], rhombi_map_of_nonnegative p hp⟩
  refine ⟨h, ?_, ?_, ?_, fun v w hEq ↦ congrArg p hEq⟩
  · intro i
    rw [Hive.boundary_left]
    change 0 ≤ p (f (Vertex.left n i.succ)) - p (f (Vertex.left n i.castSucc))
    rw [← map_sub]
    exact hp (.inr (.inr (.inr (.inr (false, i)))))
  · intro i
    rw [Hive.boundary_right]
    change 0 ≤ p (f (Vertex.right n i.succ)) - p (f (Vertex.right n i.castSucc))
    rw [← map_sub]
    exact hp (.inr (.inr (.inr (.inr (true, i)))))
  · intro v
    have hpLo := hptest _ (Finset.mem_union_left highs
      (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩))
    have hpHi := hptest _ (Finset.mem_union_right lows
      (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩))
    rw [map_sub, hfix, sub_pos] at hpLo hpHi
    have hLo : (lo v : ℝ) < (p (f v) : ℝ) := by exact_mod_cast hpLo
    have hHi : (p (f v) : ℝ) < (hi v : ℝ) := by exact_mod_cast hpHi
    change |(p (f v) : ℝ) - f v| < δ
    exact abs_lt.mpr ⟨by linarith [hlo v], by linarith [hhi' v]⟩

/-- Positive hive boundaries have rational approximations preserving all
of their zero entries. -/
theorem exists_rationalBoundary_close_preserving_zeros {b : HiveBoundary n ℝ}
    (hb : b ∈ positiveBoundary n) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : HiveBoundary n ℚ, rationalBoundaryCast a ∈ positiveBoundary n ∧
      dist b (rationalBoundaryCast a) < ε ∧
      (∀ i, b.1 i = 0 → a.1 i = 0) ∧ (∀ i, b.2.1 i = 0 → a.2.1 i = 0) ∧
      ∀ i, b.2.2 i = 0 → a.2.2 i = 0 := by
  obtain ⟨f, hf, rfl⟩ := hb
  obtain ⟨h, hL, hR, hnear, hEq⟩ := exists_rationalHive_close_preserving_equalities hf (half_pos hε)
  have hB : rationalBoundaryCast (Hive.boundary h) ∈ positiveBoundary n := (rationalBoundaryCast_mem_positiveBoundary_iff _).mpr
    ⟨⟨⟨h, rfl⟩⟩, hL, hR⟩
  refine ⟨Hive.boundary h, hB, ?_, ?_, ?_, ?_⟩
  · have closeEdge (p q : Vertex n) :
        dist (f p - f q) ((h.val p : ℝ) - (h.val q : ℝ)) < ε := by
      rw [Real.dist_eq]
      have hp := abs_lt.mp (hnear p)
      have hq := abs_lt.mp (hnear q)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
    refine ⟨(dist_pi_lt_iff hε).mpr ?_, (dist_pi_lt_iff hε).mpr ?_,
      (dist_pi_lt_iff hε).mpr ?_⟩
    · intro i
      change dist (f (Vertex.left n i.succ) - f (Vertex.left n i.castSucc))
        (((Hive.boundary h).1 i : ℚ) : ℝ) < ε
      rw [Hive.boundary_left, Rat.cast_sub]
      exact closeEdge _ _
    · intro i
      change dist (f (Vertex.right n i.succ) - f (Vertex.right n i.castSucc))
        (((Hive.boundary h).2.1 i : ℚ) : ℝ) < ε
      rw [Hive.boundary_right, Rat.cast_sub]
      exact closeEdge _ _
    · intro i
      change dist (f (Vertex.diagonal n i.succ) - f (Vertex.diagonal n i.castSucc))
        (((Hive.boundary h).2.2 i : ℚ) : ℝ) < ε
      rw [Hive.boundary_diagonal, Rat.cast_sub]
      exact closeEdge _ _
  · intro i hi
    change f (Vertex.left n i.succ) - f (Vertex.left n i.castSucc) = 0 at hi
    rw [Hive.boundary_left, hEq _ _ (sub_eq_zero.mp hi), sub_self]
  · intro i hi
    change f (Vertex.right n i.succ) - f (Vertex.right n i.castSucc) = 0 at hi
    rw [Hive.boundary_right, hEq _ _ (sub_eq_zero.mp hi), sub_self]
  · intro i hi
    change f (Vertex.diagonal n i.succ) - f (Vertex.diagonal n i.castSucc) = 0 at hi
    rw [Hive.boundary_diagonal, hEq _ _ (sub_eq_zero.mp hi), sub_self]

/-- Rational points are dense in the positive real hive boundary cone. -/
theorem positiveBoundary_subset_closure_rational (n : ℕ) :
    positiveBoundary n ⊆ closure (positiveBoundary n ∩
      Set.range (rationalBoundaryCast (n := n))) := by
  intro b hb
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a, ha, hClose, _⟩ := exists_rationalBoundary_close_preserving_zeros hb hε
  exact ⟨rationalBoundaryCast a, ⟨ha, a, rfl⟩, hClose⟩

end QtSelection.LR.Cone
