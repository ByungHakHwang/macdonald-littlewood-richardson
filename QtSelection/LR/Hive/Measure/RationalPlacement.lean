import QtSelection.LR.Hive.Saturation.Flatspace.GridEdges

/-!
# Rational placement of finite planar lattice-direction configurations

In the hive chart, a line parallel to a grid direction is determined by
one of j, i, and i-j. Applying the same rational-linear map to both chart
coordinates preserves all line equalities. Finitely many strict orders
and rational coordinate anchors can be preserved while approximating the
placement by rational points.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation

/-- The coordinate that is constant on a line in the specified grid family. -/
def lineCoordinate {R : Type*} [Sub R] (d : EdgeOrientation) (x : R × R) : R :=
  match d with
  | .vertical => x.1
  | .horizontal => x.2
  | .diagonal => x.2 - x.1

/-- At every rational pair the approximating placement is exact; at every
other point it can be chosen arbitrarily close and with identical orders
and equalities in all three parallel line families. -/
theorem exists_rational_placement {ι : Type*} [Fintype ι] (points : ι → ℝ × ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ι → ℚ × ℚ,
      (∀ p (x y : ℚ), points p = ((x : ℝ), (y : ℝ)) → q p = (x, y)) ∧
      (∀ p, |((q p).1 : ℝ) - (points p).1| < ε ∧ |((q p).2 : ℝ) - (points p).2| < ε) ∧
      (∀ (d : EdgeOrientation) (p r : ι),
        (lineCoordinate d (q p) < lineCoordinate d (q r) ↔
          lineCoordinate d (points p) < lineCoordinate d (points r)) ∧
        (lineCoordinate d (q p) = lineCoordinate d (q r) ↔
          lineCoordinate d (points p) = lineCoordinate d (points r))) := by
  classical
  let xs := (Finset.univ.image (fun p : ι ↦ (points p).1)) ∪
    (Finset.univ.image (fun p : ι ↦ (points p).2))
  let diffs := (Finset.univ : Finset (EdgeOrientation × ι × ι)).image fun e ↦
    lineCoordinate e.1 (points e.2.2) - lineCoordinate e.1 (points e.2.1)
  choose lo hlo hlo' using fun x : ℝ ↦ exists_rat_btwn (sub_lt_self x hε)
  choose hi hhi hhi' using fun x : ℝ ↦ exists_rat_btwn (lt_add_of_pos_right x hε)
  let lows := xs.image fun x ↦ x - (lo x : ℝ)
  let highs := xs.image fun x ↦ (hi x : ℝ) - x
  let tests := (diffs ∪ (lows ∪ highs)).filter fun x ↦ 0 < x
  obtain ⟨φ, hone, hpos⟩ := Hive.exists_rationalLinearMap_positive_on tests
    (fun x hx ↦ (Finset.mem_filter.mp hx).2)
  have fixed (x : ℚ) : φ (x : ℝ) = x := by
    simpa [Rat.smul_def, hone] using map_smul φ x (1 : ℝ)
  have close (x : ℝ) (hx : x ∈ xs) : |(φ x : ℝ) - x| < ε := by
    have hLoMem : x - (lo x : ℝ) ∈ lows := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hHiMem : (hi x : ℝ) - x ∈ highs := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hLo := hpos _ (Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_union_left _ hLoMem), sub_pos.mpr (hlo' x)⟩)
    have hHi := hpos _ (Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_union_right _ hHiMem), sub_pos.mpr (hhi x)⟩)
    rw [map_sub, fixed, sub_pos] at hLo hHi
    have hLoReal : (lo x : ℝ) < (φ x : ℝ) := by exact_mod_cast hLo
    have hHiReal : (φ x : ℝ) < (hi x : ℝ) := by exact_mod_cast hHi
    exact abs_lt.mpr ⟨by linarith [hlo x], by linarith [hhi' x]⟩
  let q (x : ι) := (φ (points x).1, φ (points x).2)
  have hCoord (d : EdgeOrientation) (p : ι) :
      lineCoordinate d (q p) = φ (lineCoordinate d (points p)) := by
    cases d <;> simp [lineCoordinate, q, map_sub]
  have preserves (d : EdgeOrientation) (p r : ι)
      (hlt : lineCoordinate d (points p) < lineCoordinate d (points r)) :
      lineCoordinate d (q p) < lineCoordinate d (q r) := by
    have hm : lineCoordinate d (points r) - lineCoordinate d (points p) ∈ diffs :=
      Finset.mem_image.mpr ⟨(d, p, r), Finset.mem_univ _, rfl⟩
    have hh := hpos _ (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hm, sub_pos.mpr hlt⟩)
    rw [map_sub, sub_pos, ← hCoord, ← hCoord] at hh
    exact hh
  refine ⟨q, ?_, ?_, ?_⟩
  · intro p x y hp
    simp [q, hp, fixed]
  · intro p
    exact ⟨close _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))),
      close _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))⟩
  · intro d p r
    have hEq : lineCoordinate d (points p) = lineCoordinate d (points r) →
        lineCoordinate d (q p) = lineCoordinate d (q r) := by
      intro he
      rw [hCoord, hCoord, he]
    constructor
    · refine ⟨?_, preserves d p r⟩
      intro hq
      rcases lt_trichotomy (lineCoordinate d (points p)) (lineCoordinate d (points r)) with
        hlt | he | hgt
      · exact hlt
      · exact (hq.ne (hEq he)).elim
      · exact (hq.not_gt (preserves d r p hgt)).elim
    · refine ⟨?_, hEq⟩
      intro hq
      rcases lt_trichotomy (lineCoordinate d (points p)) (lineCoordinate d (points r)) with
        hlt | he | hgt
      · exact ((preserves d p r hlt).ne hq).elim
      · exact he
      · exact ((preserves d r p hgt).ne hq.symm).elim

/-- A single positive integer dilation puts a finite rational placement
on the lattice, while leaving all directions and strict orders intact. -/
theorem exists_integral_dilation_of_rational_placement {ι : Type*} [Fintype ι]
    (q : ι → ℚ × ℚ) :
    ∃ (a : ℕ) (z : ι → ℤ × ℤ), 0 < a ∧
      ∀ p, ((z p).1 : ℚ) = (a : ℚ) * (q p).1 ∧ ((z p).2 : ℚ) = (a : ℚ) * (q p).2 := by
  classical
  let a := ∏ p : ι, (q p).1.den * (q p).2.den
  have hPos : 0 < a := Finset.prod_pos fun p _ ↦ Nat.mul_pos (q p).1.den_pos (q p).2.den_pos
  have hDiv (p : ι) : (q p).1.den * (q p).2.den ∣ a :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
  have hFirst (p : ι) : ∃ k : ℤ, (k : ℚ) = (a : ℚ) * (q p).1 :=
    exists_int_mul_of_den_dvd ((dvd_mul_right _ _).trans (hDiv p))
  have hSecond (p : ι) : ∃ k : ℤ, (k : ℚ) = (a : ℚ) * (q p).2 :=
    exists_int_mul_of_den_dvd ((dvd_mul_left _ _).trans (hDiv p))
  choose j hj using hFirst
  choose i hi using hSecond
  exact ⟨a, fun p ↦ (j p, i p), hPos, fun p ↦ ⟨hj p, hi p⟩⟩

end QtSelection.LR.Hive.Measure
