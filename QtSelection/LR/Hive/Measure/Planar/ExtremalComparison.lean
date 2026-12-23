import QtSelection.LR.Hive.Measure.Extremal
import QtSelection.LR.Hive.Measure.Planar.DominatedLatticeRealization

/-!
# Extremality among planar measures

A native extremal ray has the same proportionality property against
competitors whose planar nodes may be arbitrary real points.
-/

namespace QtSelection.LR.Hive.Measure.PlanarPresentation

open Saturation LatticePresentation

variable {n : ℕ}

private def nativeEdgeIndex (e : Edge n) : DensityIndex n :=
  match e with
  | ⟨(.vertical, _), h⟩ => .vertical _ _ h.1 h.2
  | ⟨(.horizontal, _), h⟩ => .horizontal _ _ h.1 h.2
  | ⟨(.diagonal, _), h⟩ => .diagonal _ _ h.1 h.2

private def nativeExitIndex (d : EdgeOrientation) (k : Fin (n + 1)) : DensityIndex n :=
  match d with
  | .vertical => .rayRight k (Nat.le_of_lt_succ k.isLt)
  | .horizontal => .rayDiagonal k (Nat.le_of_lt_succ k.isLt)
  | .diagonal => .rayLeft k (Nat.le_of_lt_succ k.isLt)

open Classical in
private theorem latticeDensity_eq_readingSum (D : PositiveLatticeMeasure n)
    (d : EdgeOrientation) (x : ℝ × ℝ) :
    (latticePresentation D).densityAt d x =
      ∑ e : Edge n, if e.val.1 = d ∧ OnSegment d
          (LatticePresentation.point (edgeSource e)) (LatticePresentation.point (edgeTarget e)) x
        then D.val.atIndex (nativeEdgeIndex e) else 0 := by
  unfold densityAt
  apply Finset.sum_congr rfl
  rintro ⟨⟨direction, p⟩, hp⟩ _
  cases direction <;> rfl

open Classical in
private theorem latticeExit_eq_readingSum (D : PositiveLatticeMeasure n)
    (d : EdgeOrientation) (x : ℝ) :
    (latticePresentation D).exitAt d x =
      ∑ k : Fin (n + 1), if (k.val : ℝ) = x then D.val.atIndex (nativeExitIndex d k) else 0 := by
  rw [latticePresentation_hasExits D]
  cases d <;> rfl

/-- The planar density order on canonical presentations is the order on
the finite vectors of native edge and ray densities. -/
theorem latticePresentation_dominatedBy_iff (D m : PositiveLatticeMeasure n) :
    (latticePresentation D).DominatedBy m ↔
      ∀ a : DensityIndex n, D.val.atIndex a ≤ m.val.atIndex a := by
  classical
  constructor
  · intro h
    simpa only [sample_latticePresentation] using h.sample_atIndex_le
  · intro h
    constructor <;> intro d x
    · rw [latticeDensity_eq_readingSum, latticeDensity_eq_readingSum]
      apply Finset.sum_le_sum
      intro e _
      split_ifs
      · exact h (nativeEdgeIndex e)
      · exact le_rfl
    · rw [latticeExit_eq_readingSum, latticeExit_eq_readingSum]
      apply Finset.sum_le_sum
      intro k _
      split_ifs
      · exact h (nativeExitIndex d k)
      · exact le_rfl

private theorem latticeReadings_eq_mul (D m : PositiveLatticeMeasure n) (c : ℝ)
    (h : (D.val.atIndex : DensityIndex n → ℝ) = c • m.val.atIndex) :
    (∀ d x, (latticePresentation D).densityAt d x = c * (latticePresentation m).densityAt d x) ∧
    ∀ d x, (latticePresentation D).exitAt d x = c * (latticePresentation m).exitAt d x := by
  classical
  constructor <;> intro d x
  · rw [latticeDensity_eq_readingSum, latticeDensity_eq_readingSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs
    · exact congrFun h (nativeEdgeIndex e)
    · exact (mul_zero c).symm
  · rw [latticeExit_eq_readingSum, latticeExit_eq_readingSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs
    · exact congrFun h (nativeExitIndex d k)
    · exact (mul_zero c).symm

private theorem sampleAtIndex_eq_mul {V E W F : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    (P : PlanarPresentation n V E) (Q : PlanarPresentation n W F) (c : ℝ)
    (hDensity : ∀ d x, P.densityAt d x = c * Q.densityAt d x)
    (hExit : ∀ d x, P.exitAt d x = c * Q.exitAt d x) :
    (P.sample.atIndex : DensityIndex n → ℝ) = c • Q.sample.atIndex := by
  funext a
  cases a with
  | vertical => exact hDensity .vertical _
  | horizontal => exact hDensity .horizontal _
  | diagonal => exact hDensity .diagonal _
  | rayLeft => exact hExit .diagonal _
  | rayRight => exact hExit .vertical _
  | rayDiagonal => exact hExit .horizontal _

/-- A dominated balanced planar presentation is proportional to a native
extremal measure, for arbitrary finite presentation index types. -/
theorem proportional_of_isExtremal_of_dominated {V E : Type*} [Fintype V] [Fintype E]
    (P : PlanarPresentation n V E) {m : PositiveLatticeMeasure n} (hExt : m.IsExtremal)
    (hP : P.DominatedBy m) (hBal : P.Balanced) :
    ∃ c : ℝ, 0 ≤ c ∧
      (∀ d x, P.densityAt d x = c * (latticePresentation m).densityAt d x) ∧
      ∀ d x, P.exitAt d x = c * (latticePresentation m).exitAt d x := by
  obtain ⟨D, ⟨_, hLe, hDensity, hExit⟩, _⟩ := P.existsUnique_latticeRealization_of_dominated hP hBal
  obtain ⟨c, hc, hVec⟩ := hExt.2 D hLe
  have hRead := latticeReadings_eq_mul D m c hVec
  exact ⟨c, hc, fun d x ↦ (hDensity d x).trans (hRead.1 d x),
    fun d x ↦ (hExit d x).trans (hRead.2 d x)⟩

/-- Native extremality is precisely nonvanishing of the planar measure and
proportionality of all dominated balanced finite planar presentations. -/
theorem isExtremal_iff_planar_proportional (m : PositiveLatticeMeasure n) :
    m.IsExtremal ↔
      ((∃ d x, (latticePresentation m).densityAt d x ≠ 0) ∨
        ∃ d x, (latticePresentation m).exitAt d x ≠ 0) ∧
      ∀ (V E : Type) [Fintype V] [Fintype E] (P : PlanarPresentation n V E),
        P.DominatedBy m → P.Balanced →
        ∃ c : ℝ, 0 ≤ c ∧
          (∀ d x, P.densityAt d x = c * (latticePresentation m).densityAt d x) ∧
          ∀ d x, P.exitAt d x = c * (latticePresentation m).exitAt d x := by
  let Q := latticePresentation m
  have hNonzero : ((∃ d x, Q.densityAt d x ≠ 0) ∨ ∃ d x, Q.exitAt d x ≠ 0) ↔
      (m.val.atIndex : DensityIndex n → ℝ) ≠ 0 := by
    constructor
    · intro h hZero
      have hVec : (m.val.atIndex : DensityIndex n → ℝ) = (0 : ℝ) • m.val.atIndex := by
        rwa [zero_smul]
      obtain ⟨hDensity, hExit⟩ := latticeReadings_eq_mul m m 0 hVec
      rcases h with ⟨d, x, h⟩ | ⟨d, x, h⟩
      · exact h ((hDensity d x).trans (zero_mul _))
      · exact h ((hExit d x).trans (zero_mul _))
    · intro h
      by_contra! hZero
      have hRead := sampleAtIndex_eq_mul Q Q 0
        (fun d x ↦ (hZero.1 d x).trans (zero_mul _).symm)
        (fun d x ↦ (hZero.2 d x).trans (zero_mul _).symm)
      exact h (by simpa only [Q, sample_latticePresentation, zero_smul] using hRead)
  constructor
  · intro h
    exact ⟨hNonzero.mpr h.1, fun _ _ _ _ P ↦ P.proportional_of_isExtremal_of_dominated h⟩
  · rintro ⟨hQ, hPlanar⟩
    refine ⟨hNonzero.mp hQ, ?_⟩
    intro D hD
    obtain ⟨c, hc, hDensity, hExit⟩ := hPlanar _ _ (latticePresentation D)
      ((latticePresentation_dominatedBy_iff D m).mpr hD) (latticePresentation_balanced D)
    have hRead := sampleAtIndex_eq_mul (latticePresentation D) (latticePresentation m) c hDensity hExit
    exact ⟨c, hc, by simpa only [sample_latticePresentation] using hRead⟩

end QtSelection.LR.Hive.Measure.PlanarPresentation
