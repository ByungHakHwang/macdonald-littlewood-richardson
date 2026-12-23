import QtSelection.LR.Cone.Closed

/-!
# Integral hives and the real boundary cone

Every rational feasible boundary is a positive rational multiple of an
integral hive boundary. The corresponding real rays are dense in the
real positive hive boundary cone.
-/

namespace QtSelection.LR.Cone

open Hive

variable {n : ℕ}

/-- Nonnegative scaling preserves membership in the positive boundary cone. -/
theorem smul_mem_positiveBoundary {t : ℝ} (ht : 0 ≤ t) {b : HiveBoundary n ℝ}
    (hb : b ∈ positiveBoundary n) : t • b ∈ positiveBoundary n := by
  obtain ⟨f, hf, rfl⟩ := hb
  refine ⟨t • f, ?_, (boundaryLinearMap n).map_smul t f⟩
  intro i
  rw [map_smul, smul_eq_mul]
  exact mul_nonneg ht (hf i)

private theorem rationalBoundaryCast_castBoundary (b : HiveBoundary n ℤ) :
    rationalBoundaryCast (castBoundary b) = realBoundary b := by
  ext i <;> exact Rat.cast_intCast _

private theorem rationalBoundaryCast_nsmul (d : ℕ) (b : HiveBoundary n ℚ) :
    rationalBoundaryCast (d • b) = (d : ℝ) • rationalBoundaryCast b := by
  ext i
  · change ((d • b.1 i : ℚ) : ℝ) = (d : ℝ) * (b.1 i : ℝ)
    simp only [nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast]
  · change ((d • b.2.1 i : ℚ) : ℝ) = (d : ℝ) * (b.2.1 i : ℝ)
    simp only [nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast]
  · change ((d • b.2.2 i : ℚ) : ℝ) = (d : ℝ) * (b.2.2 i : ℝ)
    simp only [nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast]

/-- An integral feasible boundary is also a feasible real boundary. -/
theorem realBoundary_mem_positiveBoundary {b : HiveBoundary n ℤ}
    (h : Nonempty (Fibre b)) (hL : ∀ i, 0 ≤ b.1 i) (hR : ∀ i, 0 ≤ b.2.1 i) :
    realBoundary b ∈ positiveBoundary n := by
  obtain ⟨g⟩ := h
  rw [← rationalBoundaryCast_castBoundary, rationalBoundaryCast_mem_positiveBoundary_iff]
  have hcast {a b c e : Vertex n} (h : g.val.val a + g.val.val b ≤ g.val.val c + g.val.val e) :
      (g.val.val a : ℚ) + g.val.val b ≤ (g.val.val c : ℚ) + g.val.val e := by
    exact_mod_cast h
  let f : Hive n ℚ := ⟨fun v => g.val.val v, by
    change (g.val.val (Vertex.origin n) : ℚ) = 0
    exact_mod_cast g.val.apply_origin, by
    exact ⟨fun j i hj hi => hcast (g.val.rhombusConcave.1 j i hj hi),
      fun j i hj hi => hcast (g.val.rhombusConcave.2.1 j i hj hi),
      fun j i hj hi => hcast (g.val.rhombusConcave.2.2 j i hj hi)⟩⟩
  refine ⟨⟨⟨f, ?_⟩⟩, (fun i => ?_), fun i => ?_⟩
  · rw [← g.property]
    ext i
    · exact (Int.cast_sub _ _).symm
    · exact (Int.cast_sub _ _).symm
    · exact (Int.cast_sub _ _).symm
  · change 0 ≤ (b.1 i : ℚ)
    exact_mod_cast hL i
  · change 0 ≤ (b.2.1 i : ℚ)
    exact_mod_cast hR i

/-- Nonnegative real multiples of feasible integral hive boundaries. -/
def integralBoundaryRays (n : ℕ) : Set (HiveBoundary n ℝ) :=
  {x | ∃ (b : HiveBoundary n ℤ) (t : ℝ), Nonempty (Fibre b) ∧
    (∀ i, 0 ≤ b.1 i) ∧ (∀ i, 0 ≤ b.2.1 i) ∧ 0 ≤ t ∧ t • realBoundary b = x}

theorem integralBoundaryRays_subset_positiveBoundary (n : ℕ) :
    integralBoundaryRays n ⊆ positiveBoundary n := by
  rintro _ ⟨b, t, h, hL, hR, ht, rfl⟩
  exact smul_mem_positiveBoundary ht (realBoundary_mem_positiveBoundary h hL hR)

/-- Every feasible rational hive boundary lies on a ray through a feasible integral boundary. -/
theorem rationalBoundaryCast_mem_integralBoundaryRays {b : HiveBoundary n ℚ}
    (hb : rationalBoundaryCast b ∈ positiveBoundary n) :
    rationalBoundaryCast b ∈ integralBoundaryRays n := by
  obtain ⟨⟨h⟩, hL, hR⟩ := (rationalBoundaryCast_mem_positiveBoundary_iff b).mp hb
  obtain ⟨d, hd, g, hg⟩ := exists_integerHive_dilation h.val
  rw [h.property] at hg
  have hEq : realBoundary (boundary g) = (d : ℝ) • rationalBoundaryCast b := by
    rw [← rationalBoundaryCast_castBoundary, hg, rationalBoundaryCast_nsmul]
  refine ⟨boundary g, (d : ℝ)⁻¹, ⟨⟨g, rfl⟩⟩, ?_, ?_, by positivity, ?_⟩
  · intro i
    have hi := congrArg (fun b : HiveBoundary n ℚ => b.1 i) hg
    change ((boundary g).1 i : ℚ) = d • b.1 i at hi
    have hh : 0 ≤ ((boundary g).1 i : ℚ) := hi ▸ nsmul_nonneg (hL i) d
    exact_mod_cast hh
  · intro i
    have hi := congrArg (fun b : HiveBoundary n ℚ => b.2.1 i) hg
    change ((boundary g).2.1 i : ℚ) = d • b.2.1 i at hi
    have hh : 0 ≤ ((boundary g).2.1 i : ℚ) := hi ▸ nsmul_nonneg (hR i) d
    exact_mod_cast hh
  · rw [hEq, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), one_smul]

/-- The real positive hive boundary cone is the closure of the rays through its
feasible integral boundaries. -/
theorem closure_integralBoundaryRays (n : ℕ) :
    closure (integralBoundaryRays n) = positiveBoundary n := by
  refine (closure_minimal (integralBoundaryRays_subset_positiveBoundary n)
    (isClosed_positiveBoundary n)).antisymm ?_
  rw [← closure_rational_positiveBoundary n]
  apply closure_mono
  rintro _ ⟨hb, ⟨b, rfl⟩⟩
  exact rationalBoundaryCast_mem_integralBoundaryRays hb

end QtSelection.LR.Cone
