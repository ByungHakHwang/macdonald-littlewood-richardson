module

public import QtSelection.LR.Hive
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic

/-!
# Rational hive fibres and denominator clearing

Two rational hives with a common integral boundary can be dilated by one
positive integer to give integer hives with the same dilated boundary.
Consequently, uniqueness of every positive integer dilation gives uniqueness
of the rational fibre.
-/

public section

namespace QtSelection.LR.Hive

variable {n : ℕ}

/-- The componentwise inclusion of integer boundaries into rational boundaries. -/
@[expose] def castBoundary : HiveBoundary n ℤ →+ HiveBoundary n ℚ where
  toFun b := (fun i => b.1 i, fun i => b.2.1 i, fun i => b.2.2 i)
  map_zero' := by ext <;> exact Int.cast_zero
  map_add' b c := by ext <;> exact Int.cast_add _ _

theorem castBoundary_injective : Function.Injective (castBoundary (n := n)) := by
  intro b c eq
  apply Prod.ext
  · funext i
    exact Int.cast_injective (α := ℚ) (congrArg (fun b => b.1 i) eq)
  · apply Prod.ext
    · funext i
      exact Int.cast_injective (α := ℚ) (congrArg (fun b => b.2.1 i) eq)
    · funext i
      exact Int.cast_injective (α := ℚ) (congrArg (fun b => b.2.2 i) eq)

theorem exists_int_mul_of_den_dvd {d : ℕ} {x : ℚ} (hd : x.den ∣ d) :
    ∃ z : ℤ, (z : ℚ) = (d : ℚ) * x := by
  obtain ⟨m, rfl⟩ := hd
  refine ⟨(m : ℤ) * x.num, ?_⟩
  push_cast
  have hden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  calc
    (m : ℚ) * (x.num : ℚ) = (x.den : ℚ) * (m : ℚ) * ((x.num : ℚ) / x.den) := by
      field_simp
    _ = _ := by rw [Rat.num_div_den]

private theorem common_denominator (f g : Vertex n → ℚ) :
    ∃ d : ℕ, 0 < d ∧
      (∀ p, ∃ z : ℤ, (z : ℚ) = (d : ℚ) * f p) ∧
      (∀ p, ∃ z : ℤ, (z : ℚ) = (d : ℚ) * g p) := by
  classical
  let d := ∏ p : Vertex n, (f p).den * (g p).den
  have hd : 0 < d := Finset.prod_pos fun p _ => Nat.mul_pos (f p).den_pos (g p).den_pos
  have hdiv (p : Vertex n) : (f p).den * (g p).den ∣ d :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
  exact ⟨d, hd, fun p => exists_int_mul_of_den_dvd ((dvd_mul_right _ _).trans (hdiv p)),
    fun p => exists_int_mul_of_den_dvd ((dvd_mul_left _ _).trans (hdiv p))⟩

private theorem exists_scaled_hive {d : ℕ} (h : Hive n ℚ)
    (integral : ∀ p, ∃ z : ℤ, (z : ℚ) = (d : ℚ) * h.val p) :
    ∃ g : IntegerHive n, ∀ p, (g.val p : ℚ) = (d : ℚ) * h.val p := by
  choose values eq using integral
  have hzero : values (Vertex.origin n) = 0 := by
    have hz := eq (Vertex.origin n)
    rw [h.apply_origin, mul_zero] at hz
    exact_mod_cast hz
  have hle (a b c e : Vertex n) (hr : h.val a + h.val b ≤ h.val c + h.val e) :
      values a + values b ≤ values c + values e := by
    have hscaled := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℚ) d)
    have hcast : (values a : ℚ) + (values b : ℚ) ≤ (values c : ℚ) + (values e : ℚ) := by
      simpa only [eq, mul_add] using hscaled
    exact_mod_cast hcast
  have hconc : RhombusConcave values := by
    refine ⟨fun j i hj hi => ?_, fun j i hj hi => ?_, fun j i hj hi => ?_⟩
    · exact hle _ _ _ _ (h.rhombusConcave.1 j i hj hi)
    · exact hle _ _ _ _ (h.rhombusConcave.2.1 j i hj hi)
    · exact hle _ _ _ _ (h.rhombusConcave.2.2 j i hj hi)
  exact ⟨⟨values, hzero, hconc⟩, eq⟩

private theorem boundary_scaled_hive {h : Hive n ℚ} {g : IntegerHive n} {d : ℕ}
    (hvalues : ∀ p, (g.val p : ℚ) = (d : ℚ) * h.val p) :
    castBoundary (boundary g) = d • boundary h := by
  ext i
  · change ((boundary g).1 i : ℚ) = d • (boundary h).1 i
    simp only [boundary_left, Int.cast_sub, hvalues, nsmul_eq_mul, mul_sub]
  · change ((boundary g).2.1 i : ℚ) = d • (boundary h).2.1 i
    simp only [boundary_right, Int.cast_sub, hvalues, nsmul_eq_mul, mul_sub]
  · change ((boundary g).2.2 i : ℚ) = d • (boundary h).2.2 i
    simp only [boundary_diagonal, Int.cast_sub, hvalues, nsmul_eq_mul, mul_sub]

/-- Every rational hive has a positive integral dilation whose boundary agrees with the
dilated rational boundary after casting. -/
theorem exists_integerHive_dilation (h : Hive n ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ g : IntegerHive n, castBoundary (boundary g) = d • boundary h := by
  obtain ⟨d, hd, hint, _⟩ := common_denominator h.val 0
  obtain ⟨g, hg⟩ := exists_scaled_hive h hint
  exact ⟨d, hd, g, boundary_scaled_hive hg⟩

/-- A rational hive fibre above an integral boundary is subsingleton when each
positive integral dilation of that boundary has a subsingleton integer fibre. -/
theorem rational_fibre_subsingleton_of_integral_stretches (b : HiveBoundary n ℤ)
    (uniqueStretch : ∀ d : ℕ, 0 < d → Subsingleton (Fibre (d • b))) :
    Subsingleton (Fibre (castBoundary b)) := by
  refine ⟨fun h h' => ?_⟩
  obtain ⟨d, hd, hint, hint'⟩ := common_denominator h.val.val h'.val.val
  obtain ⟨g, hg⟩ := exists_scaled_hive h.val hint
  obtain ⟨g', hg'⟩ := exists_scaled_hive h'.val hint'
  have scaled_boundary (x : Fibre (castBoundary b)) (y : IntegerHive n)
      (hvalues : ∀ p, (y.val p : ℚ) = (d : ℚ) * x.val.val p) : boundary y = d • b := by
    apply castBoundary_injective
    rw [boundary_scaled_hive hvalues, x.property, map_nsmul]
  have heq : g = g' := congrArg Subtype.val <|
    (uniqueStretch d hd).elim
      (⟨g, scaled_boundary h g hg⟩ : Fibre (d • b))
      (⟨g', scaled_boundary h' g' hg'⟩ : Fibre (d • b))
  apply Subtype.ext
  apply Subtype.ext
  funext p
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne' : (d : ℚ) ≠ 0)
  rw [← hg p, ← hg' p, heq]

end QtSelection.LR.Hive
