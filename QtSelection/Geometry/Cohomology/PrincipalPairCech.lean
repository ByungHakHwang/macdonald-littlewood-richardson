import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The augmented Čech complex of two principal opens

Sections agreeing over the intersection of the two principal opens glue
uniquely over the affine scheme when the two equations are a regular pair.
-/

noncomputable section

open IsLocalization

namespace QtSelection.Geometry.Cohomology

variable {R : Type*} [CommRing R] {x y : R}

private theorem dvd_of_mul_eq_pow_mul (hx : IsLeftRegular x)
    (hy : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {x}) y))
    (k : ℕ) {a b : R} (h : y * a = x ^ k * b) : x ^ k ∣ a := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    let π := Ideal.Quotient.mk (Ideal.span {x})
    have hxπ : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have haπ : π a = 0 := by
      apply hy
      change π y * π a = π y * 0
      simpa only [map_mul, map_pow, hxπ, zero_pow (Nat.succ_ne_zero k), zero_mul, mul_zero]
        using congrArg π h
    obtain ⟨a', rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp haπ)
    have h' : y * a' = x ^ k * b := hx (by simpa only [pow_succ, mul_assoc, mul_left_comm] using h)
    obtain ⟨c, rfl⟩ := ih h'
    exact ⟨c, by rw [pow_succ]; ac_rfl⟩

/-- The first two degrees of the augmented Čech complex of `D(x), D(y)`
are exact for a regular pair `x, y`. This gives a concrete section and its
uniqueness from the two compatible fractions. -/
theorem existsUnique_principalPairCech_glue (hx : IsRegular x)
    (hy : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {x}) y))
    (a : Localization.Away x) (b : Localization.Away y)
    (hab : Away.awayToAwayRight (P := Localization.Away (x * y)) x y a =
      Away.awayToAwayLeft (P := Localization.Away (x * y)) y x b) :
    ∃! c : R, algebraMap R (Localization.Away x) c = a ∧
      algebraMap R (Localization.Away y) c = b := by
  let A := Localization.Away x
  let B := Localization.Away y
  let C := Localization.Away (x * y)
  let f : A →+* C := Away.awayToAwayRight x y
  let g : B →+* C := Away.awayToAwayLeft y x
  obtain ⟨⟨a₀, s, ⟨k, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers x) a
  obtain ⟨⟨b₀, t, ⟨l, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers y) b
  have hax : a * algebraMap R A (x ^ k) = algebraMap R A a₀ := ha
  have hby : b * algebraMap R B (y ^ l) = algebraMap R B b₀ := hb
  have hfa : f a * algebraMap R C (x ^ k) = algebraMap R C a₀ := by
    simpa only [map_mul, f, Away.awayToAwayRight_eq] using congrArg f hax
  have hgb : g b * algebraMap R C (y ^ l) = algebraMap R C b₀ := by
    simpa only [map_mul, g, Away.awayToAwayLeft_eq] using congrArg g hby
  have hcross : algebraMap R C (y ^ l * a₀) = algebraMap R C (x ^ k * b₀) := by
    rw [map_mul, map_mul, ← hfa, ← hgb]
    change f a = g b at hab
    rw [hab]
    ac_rfl
  obtain ⟨⟨s, m, rfl⟩, hs⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (x * y)) C).mp hcross
  have hs' : y ^ (l + m) * a₀ = x ^ k * (y ^ m * b₀) := by
    apply (hx.pow m).left
    rw [pow_add]
    exact (by simpa only [mul_pow, mul_assoc, mul_left_comm, mul_comm] using hs)
  obtain ⟨c, hc⟩ := dvd_of_mul_eq_pow_mul hx.left
    (by simpa only [map_pow] using hy.pow (l + m)) k hs'
  have hxa : algebraMap R A c = a := by
    apply (IsLocalization.map_units A (⟨x ^ k, k, rfl⟩ : Submonoid.powers x)).mul_right_cancel
    rw [hax, hc, map_mul, mul_comm]
  have hyb : algebraMap R B c = b := by
    apply (IsLocalization.map_units B (⟨y ^ l, l, rfl⟩ : Submonoid.powers y)).mul_right_cancel
    rw [hby, ← map_mul]
    apply (IsLocalization.eq_iff_exists (Submonoid.powers y) B).2
    refine ⟨⟨y ^ m, m, rfl⟩, ?_⟩
    change y ^ m * (c * y ^ l) = y ^ m * b₀
    apply (hx.pow k).left
    rw [hc, pow_add] at hs'
    calc
      x ^ k * (y ^ m * (c * y ^ l)) = (y ^ l * y ^ m) * (x ^ k * c) := by ac_rfl
      _ = x ^ k * (y ^ m * b₀) := hs'
  refine ⟨c, ⟨hxa, hyb⟩, ?_⟩
  intro c' hc'
  apply (IsLocalization.injective_iff_isRegular (S := A) (Submonoid.powers x)).mpr ?_
    (hc'.1.trans hxa.symm)
  rintro ⟨s, j, rfl⟩
  exact hx.pow j

/-- Inverting a regular element stays injective after arbitrary principal
localization. -/
theorem injective_principalOverlap_of_regular (hx : IsRegular x) (z : R) :
    Function.Injective (Away.awayToAwayRight (S := Localization.Away z)
      (P := Localization.Away (z * x)) z x) := by
  let A := Localization.Away z
  let C := Localization.Away (z * x)
  let f : A →+* C := Away.awayToAwayRight z x
  intro u v huv
  obtain ⟨a, b, s, ha, hb⟩ := IsLocalization.surj₂ (Submonoid.powers z) A u v
  have hcross : algebraMap R C a = algebraMap R C b := by
    change f u = f v at huv
    calc
      algebraMap R C a = f u * algebraMap R C s := by
        simpa only [map_mul, f, Away.awayToAwayRight_eq] using congrArg f ha.symm
      _ = f v * algebraMap R C s := by rw [huv]
      _ = algebraMap R C b := by
        simpa only [map_mul, f, Away.awayToAwayRight_eq] using congrArg f hb
  obtain ⟨⟨t, n, rfl⟩, ht⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (z * x)) C).mp hcross
  have hab : algebraMap R A a = algebraMap R A b := by
    apply (IsLocalization.eq_iff_exists (Submonoid.powers z) A).2
    refine ⟨⟨z ^ n, n, rfl⟩, (hx.pow n).left ?_⟩
    simpa only [mul_pow, mul_assoc, mul_left_comm, mul_comm] using ht
  apply (IsLocalization.map_units A s).mul_right_cancel
  rw [ha, hb, hab]

/-- Compatible sections on any family of principal opens extend uniquely
when two of its equations are a regular pair. -/
theorem existsUnique_principalCech_glue_of_regular_pair {ι : Type*}
    (q : ι → R) (i₀ i₁ : ι) (h₀ : IsRegular (q i₀))
    (h₁ : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {q i₀}) (q i₁)))
    (a : ∀ i, Localization.Away (q i))
    (h : ∀ i j, Away.awayToAwayRight (P := Localization.Away (q i * q j)) (q i) (q j) (a i) =
      Away.awayToAwayLeft (P := Localization.Away (q i * q j)) (q j) (q i) (a j)) :
    ∃! r : R, ∀ i, algebraMap R (Localization.Away (q i)) r = a i := by
  obtain ⟨r, hr, huniq⟩ := existsUnique_principalPairCech_glue h₀ h₁ (a i₀) (a i₁) (h i₀ i₁)
  refine ⟨r, ?_, fun s hs ↦ huniq s ⟨hs i₀, hs i₁⟩⟩
  intro i
  apply injective_principalOverlap_of_regular h₀
  rw [Away.awayToAwayRight_eq, h i i₀, ← hr.1, Away.awayToAwayLeft_eq]

end QtSelection.Geometry.Cohomology
