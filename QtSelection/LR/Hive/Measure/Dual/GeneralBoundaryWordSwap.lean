import QtSelection.LR.Hive.Measure.Dual.GeometricBoundaryWordSwap

/-!
# The dual boundary words of arbitrary integral lattice measures

Balance and nonnegativity make the density of an origin ray available
along the whole side AB and at its two other exit rays. Removing this
tripod gives a normalized positive hive, without imposing any rigidity
or strict positivity on its boundary.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation BoundaryWord

variable {n : ℕ}

/-- The ordinary lattice support condition with the second-direction
exit ray at the origin allowed. -/
def HasTriangularSupport (D : LatticeDensities ℝ) (n : ℕ) : Prop :=
  ({ D with diagonalExit := fun i ↦ if i = 0 then 0 else D.diagonalExit i } :
    LatticeDensities ℝ).Supported n

/-- The three rays through A, with the first direction continuing to B
before leaving the triangle. -/
def originTripod (n : ℕ) (c : ℝ) : LatticeDensities ℝ where
  vertical j i := if j = 0 ∧ i < n then c else 0
  horizontal := 0
  diagonal := 0
  leftExit i := if i = 0 then c else 0
  rightExit i := if i = 0 then c else 0
  diagonalExit i := if i = 0 then c else 0

private theorem originTripod_balanced (n : ℕ) (c : ℝ) : (originTripod n c).Balanced n := by
  intro j i hji hin
  by_cases hj : j = 0
  · subst j
    by_cases hi : i = 0
    · subst i
      by_cases hn : n = 0
      · subst n
        simp [originTripod, LatticeDensities.flux₁, LatticeDensities.flux₂, LatticeDensities.flux₃]
      · have hpos := Nat.pos_of_ne_zero hn
        simp [originTripod, LatticeDensities.flux₁, LatticeDensities.flux₂, LatticeDensities.flux₃,
          hpos, Ne.symm hn]
    · have hiPos := Nat.pos_of_ne_zero hi
      have hPrev : i - 1 < n := by omega
      by_cases hLast : i = n
      · subst i
        simp [originTripod, LatticeDensities.flux₁, LatticeDensities.flux₂, LatticeDensities.flux₃,
          hi, hiPos, hPrev, Ne.symm hi]
      · have hlt := lt_of_le_of_ne hin hLast
        simp [originTripod, LatticeDensities.flux₁, LatticeDensities.flux₂, LatticeDensities.flux₃,
          hi, hiPos, hPrev, hLast, hlt, Ne.symm hi]
  · have hi : i ≠ 0 := by omega
    simp [originTripod, LatticeDensities.flux₁, LatticeDensities.flux₂, LatticeDensities.flux₃, hj, hi]

private theorem normalized_support (D : LatticeDensities ℝ) (h : HasTriangularSupport D n) :
    (D - originTripod n (D.diagonalExit 0)).Supported n where
  vertical_zero j i hij := by
    have ht : ¬ (j = 0 ∧ i < n) := fun ⟨hj, hi⟩ ↦ hij ⟨by omega, hi⟩
    have hv : D.vertical j i = 0 := h.vertical_zero j i hij
    simp [originTripod, ht, hv]
  horizontal_zero j i hij := by
    have hh : D.horizontal j i = 0 := h.horizontal_zero j i hij
    simp [originTripod, hh]
  diagonal_zero j i hij := by
    have hd : D.diagonal j i = 0 := h.diagonal_zero j i hij
    simp [originTripod, hd]
  leftExit_zero i hi := by
    have hL : D.leftExit i = 0 := h.leftExit_zero i hi
    simp [originTripod, show i ≠ 0 by omega, hL]
  rightExit_zero i hi := by
    have hR : D.rightExit i = 0 := h.rightExit_zero i hi
    simp [originTripod, show i ≠ 0 by omega, hR]
  diagonalExit_zero i hi := by
    have hNot : i ≠ 0 := by omega
    have hOld := h.diagonalExit_zero i hi
    change (if i = 0 then 0 else D.diagonalExit i) = 0 at hOld
    simp [originTripod, hNot, show D.diagonalExit i = 0 by simpa only [hNot, ite_false] using hOld]
  diagonalExit_origin := by simp [originTripod]

private theorem origin_le_leftExit (D : LatticeDensities ℝ) (h : HasTriangularSupport D n)
    (hBal : D.Balanced n) (hNonneg : ∀ a : DensityIndex n, 0 ≤ D.atIndex a) :
    D.diagonalExit 0 ≤ D.leftExit 0 := by
  have hz := (hBal 0 0 le_rfl (Nat.zero_le _)).2
  have hH : D.horizontal 0 0 = 0 := h.horizontal_zero 0 0 (by simp)
  simp only [LatticeDensities.flux₂, LatticeDensities.flux₃, hH, ite_true, lt_self_iff_false,
    ite_false, zero_add, sub_zero] at hz
  have hDiag : 0 ≤ D.diagonal 0 0 := by
    by_cases hn : 0 < n
    · exact hNonneg (.diagonal 0 0 le_rfl hn)
    · rw [h.diagonal_zero 0 0 (fun _h ↦ hn _h.2)]
  linarith only [hz, hDiag]

private theorem origin_le_flow (D : LatticeDensities ℝ) (h : HasTriangularSupport D n)
    (hBal : D.Balanced n) (hNonneg : ∀ a : DensityIndex n, 0 ≤ D.atIndex a)
    (i : ℕ) (hi : i ≤ n) :
    D.diagonalExit 0 ≤ D.vertical 0 i + (if i = n then D.rightExit 0 else 0) := by
  induction i with
  | zero =>
    have hz := (hBal 0 0 le_rfl hi).1
    have hH : D.horizontal 0 0 = 0 := h.horizontal_zero 0 0 (by simp)
    simpa [LatticeDensities.flux₁, LatticeDensities.flux₂, hH] using hz.ge
  | succ i ih =>
    have hlt : i < n := by omega
    have hPrev := ih hlt.le
    simp only [hlt.ne, ite_false, add_zero] at hPrev
    have hFlow := (hBal 0 (i + 1) (Nat.zero_le _) hi).1
    have hH := hNonneg (.horizontal 0 (i + 1) (Nat.succ_pos _) hi)
    change 0 ≤ D.horizontal 0 (i + 1) at hH
    have hNot : (0 : ℕ) ≠ i + 1 := by omega
    simp only [LatticeDensities.flux₁, LatticeDensities.flux₂, Nat.zero_lt_succ, ite_true,
      Nat.add_sub_cancel, hNot, ite_false, lt_self_iff_false, sub_zero, add_zero] at hFlow
    linarith only [hPrev, hFlow, hH]

private theorem normalized_nonneg (D : LatticeDensities ℝ) (h : HasTriangularSupport D n)
    (hBal : D.Balanced n) (hNonneg : ∀ a : DensityIndex n, 0 ≤ D.atIndex a) :
    ∀ a : DensityIndex n, 0 ≤ (D - originTripod n (D.diagonalExit 0)).atIndex a := by
  intro a
  have hLeft := origin_le_leftExit D h hBal hNonneg
  have hFlow := origin_le_flow D h hBal hNonneg
  have hRight : D.diagonalExit 0 ≤ D.rightExit 0 := by
    have hn := hFlow n le_rfl
    have hv : D.vertical 0 n = 0 := h.vertical_zero 0 n (by simp)
    simpa [hv] using hn
  cases a with
  | vertical j i hji hin =>
    have hOld := hNonneg (.vertical j i hji hin)
    change 0 ≤ D.vertical j i at hOld
    change 0 ≤ D.vertical j i - (if j = 0 ∧ i < n then D.diagonalExit 0 else 0)
    by_cases hj : j = 0
    · subst j
      have hi : D.diagonalExit 0 ≤ D.vertical 0 i := by simpa [hin.ne] using hFlow i hin.le
      simp [hin, sub_nonneg.mpr hi]
    · simpa [hj] using hOld
  | horizontal j i hji hin =>
    simpa [LatticeDensities.atIndex, originTripod] using hNonneg (.horizontal j i hji hin)
  | diagonal j i hji hin =>
    simpa [LatticeDensities.atIndex, originTripod] using hNonneg (.diagonal j i hji hin)
  | rayLeft j hj =>
    change 0 ≤ D.leftExit j - (if j = 0 then D.diagonalExit 0 else 0)
    by_cases hj0 : j = 0
    · simpa [hj0] using sub_nonneg.mpr hLeft
    · simpa [hj0, LatticeDensities.atIndex] using hNonneg (.rayLeft j hj)
  | rayRight j hj =>
    change 0 ≤ D.rightExit j - (if j = 0 then D.diagonalExit 0 else 0)
    by_cases hj0 : j = 0
    · simpa [hj0] using sub_nonneg.mpr hRight
    · simpa [hj0, LatticeDensities.atIndex] using hNonneg (.rayRight j hj)
  | rayDiagonal j hj =>
    change 0 ≤ D.diagonalExit j - (if j = 0 then D.diagonalExit 0 else 0)
    by_cases hj0 : j = 0
    · simp [hj0]
    · simpa [hj0, LatticeDensities.atIndex] using hNonneg (.rayDiagonal j hj)

/-- Removing the origin tripod leaves the measure of a positive hive.
The primal exit densities are recovered at their original coordinates. -/
theorem exists_positiveHive_sideExits_of_balanced (D : LatticeDensities ℝ)
    (h : HasTriangularSupport D n) (hBal : D.Balanced n)
    (hNonneg : ∀ a : DensityIndex n, 0 ≤ D.atIndex a) :
    ∃ f : Cone.positiveHiveLabels n,
      LatticeDensities.fromLabels f.val = D - originTripod n (D.diagonalExit 0) ∧
      ∀ d j, j ≤ n → sideExitWithOrigin f.val (D.diagonalExit 0) d j = latticeSideExit D n d j := by
  let c := D.diagonalExit 0
  let D' : PositiveLatticeMeasure n := ⟨D - originTripod n c, normalized_support D h,
    hBal.sub (originTripod_balanced n c), normalized_nonneg D h hBal hNonneg⟩
  let f := (positiveLabelsEquivLatticeMeasures n).symm D'
  have hEq := congrArg Subtype.val ((positiveLabelsEquivLatticeMeasures n).apply_symm_apply D')
  change LatticeDensities.fromLabels f.val = D - originTripod n c at hEq
  refine ⟨f, hEq, fun d j hjn ↦ ?_⟩
  unfold sideExitWithOrigin
  rw [hEq]
  cases d with
  | vertical => simp [latticeSideExit, originTripod, c]
  | horizontal => simp [latticeSideExit, originTripod, c]
  | diagonal =>
    by_cases hj : n - j = 0
    · have he : j = n := by omega
      simp [latticeSideExit, originTripod, he, c]
    · have he : j ≠ n := by omega
      simp [latticeSideExit, originTripod, hj, he]

/-- The unreflected dual boundary word on each side is obtained by
exchanging horizontal and vertical steps for an arbitrary positive
balanced lattice measure with integral exit densities. -/
theorem unreflectedDualWords_of_integral_latticeMeasure (D : LatticeDensities ℝ)
    (h : HasTriangularSupport D n) (hBal : D.Balanced n)
    (hNonneg : ∀ a : DensityIndex n, 0 ≤ D.atIndex a)
    (density : EdgeOrientation → ℕ → ℕ)
    (hDensity : ∀ d j, j ≤ n → (density d j : ℝ) = latticeSideExit D n d j) :
    ∃ f : Cone.positiveHiveLabels n,
      LatticeDensities.fromLabels f.val = D - originTripod n (D.diagonalExit 0) ∧
      ∀ d,
        let weight := ∑ j ∈ Finset.range (n + 1), density d j
        (weight : ℝ) = outputPart f.val 1 + D.diagonalExit 0 ∧
        exitWord weight (unreflectedDualRayMultiplicity f.val (D.diagonalExit 0) d) =
          (exitWord n (density d)).map Step.swap := by
  obtain ⟨f, hF, hf⟩ := exists_positiveHive_sideExits_of_balanced D h hBal hNonneg
  exact ⟨f, hF, fun d ↦ unreflectedDual_exitWord_of_integral_side f.val (D.diagonalExit 0) d (density d)
    (fun j hj ↦ (hDensity d j hj).trans (hf d j hj).symm)⟩

end QtSelection.LR.Hive.Measure.Inflation
