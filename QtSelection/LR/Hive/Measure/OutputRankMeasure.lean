import QtSelection.LR.Hive.Measure.Dual.CornerEquality
import QtSelection.LR.Horn.Spectra.SpectralHiveEquivalence

/-!
# The canonical measure at the output rank

For an LR-one triple, the hive in the rank of the output is unique.
This file computes the attachment count of its nonnegative balanced measure.
It also identifies the capped LR face dimension with the dimension of the
signed balanced densities supported on that measure.
-/

noncomputable section

namespace QtSelection.LR.Hive.Measure

open QtSelection.LR.Cone QtSelection.LR.Horn Inflation

variable {lam mu nu : YoungDiagram}

/-- The real hive of an LR-one triple in the rank of its output. -/
def outputRankHive (hOne : coefficient lam mu nu = 1) : Hive (nu.colLen 0) ℝ :=
  Classical.choose (exists_paddedBoundaryDirection_finrank_eq_of_coefficient_eq_one hOne)

theorem outputRankHive_boundary (hOne : coefficient lam mu nu = 1) :
    boundary (outputRankHive hOne) = realBoundary (shapeBoundary (nu.colLen 0) lam mu nu) :=
  (Classical.choose_spec (exists_paddedBoundaryDirection_finrank_eq_of_coefficient_eq_one hOne)).1

theorem outputRankHive_positive (hOne : coefficient lam mu nu = 1) :
    (outputRankHive hOne).val ∈ positiveHiveLabels (nu.colLen 0) :=
  (Classical.choose_spec (exists_paddedBoundaryDirection_finrank_eq_of_coefficient_eq_one hOne)).2.1

theorem outputRankHive_unique (hOne : coefficient lam mu nu = 1)
    {h : Hive (nu.colLen 0) ℝ}
    (hb : boundary h = realBoundary (shapeBoundary (nu.colLen 0) lam mu nu)) :
    h = outputRankHive hOne := by
  let h₀ := outputRankHive hOne
  have hu : Subsingleton (Fibre (boundary h₀)) :=
    (Classical.choose_spec (exists_paddedBoundaryDirection_finrank_eq_of_coefficient_eq_one hOne)).2.2.1
  exact congrArg Subtype.val (hu.elim ⟨h, hb.trans (outputRankHive_boundary hOne).symm⟩ ⟨h₀, rfl⟩)

/-- The balanced lattice measure of the unique hive in the rank of the output. -/
def outputRankLatticeMeasure (hOne : coefficient lam mu nu = 1) :
    PositiveLatticeMeasure (nu.colLen 0) :=
  positiveLabelsEquivLatticeMeasures _ ⟨(outputRankHive hOne).val, outputRankHive_positive hOne⟩

/-- The native measure has one attachment per corner, with the final
output corner omitted. Natural subtraction also covers the empty triple. -/
theorem outputRankLatticeMeasure_attachmentCount (hOne : coefficient lam mu nu = 1) :
    (outputRankLatticeMeasure hOne).val.attachmentCount (nu.colLen 0) =
      cornerCount lam + cornerCount mu + cornerCount nu - 1 := by
  have hPos : 0 < coefficient lam mu nu := hOne.symm ▸ Nat.one_pos
  obtain ⟨hLam, hMu⟩ := input_height_le_output_of_coefficient_pos hPos
  exact attachmentCount_eq_cornerCounts_sub_one (outputRankHive_boundary hOne) hLam hMu rfl

/-- The capped LR face dimension is the dimension of the signed
balanced densities supported on the canonical output-rank measure. -/
theorem finrank_cappedBoundaryDirections_eq_outputRankSupportedDirections
    (hOne : coefficient lam mu nu = 1) :
    Module.finrank ℝ (cappedBoundaryDirectionSubmodule lam mu nu) =
      Module.finrank ℝ (outputRankLatticeMeasure hOne).supportedDirections := by
  have h := (Classical.choose_spec (exists_paddedBoundaryDirection_finrank_eq_of_coefficient_eq_one hOne)).2.2.2
  unfold PositiveLatticeMeasure.supportedDirections outputRankLatticeMeasure
  rw [support_positiveLabelsEquivLatticeMeasures]
  exact h

private theorem positiveBoundary_eq_nonnegativeSpectra (n : ℕ) :
    positiveBoundary n = {b : HiveBoundary n ℝ | HermitianSpectra b.1 b.2.1 b.2.2 ∧
      (∀ i, 0 ≤ b.1 i) ∧ (∀ i, 0 ≤ b.2.1 i)} := by
  ext b
  constructor
  · intro hb
    obtain ⟨_, ha, hc⟩ := mem_positiveBoundary_iff.mp hb
    exact ⟨(hermitianSpectra_iff_mem_positiveBoundary_of_nonnegative ha hc).mpr hb, ha, hc⟩
  · rintro ⟨hb, ha, hc⟩
    exact (hermitianSpectra_iff_mem_positiveBoundary_of_nonnegative ha hc).mp hb

/-- The output-rank spectral face has the same dimension as
the input-capped LR face, including the rank-zero case. -/
theorem finrank_outputRankSpectralFace_eq_cappedBoundaryDirections
    (hOne : coefficient lam mu nu = 1) :
    let n := nu.colLen 0
    Module.finrank ℝ (Submodule.span ℝ (twoSidedDirections
      {b : HiveBoundary n ℝ | HermitianSpectra b.1 b.2.1 b.2.2 ∧
        (∀ i, 0 ≤ b.1 i) ∧ (∀ i, 0 ≤ b.2.1 i)}
      (realBoundary (shapeBoundary n lam mu nu)))) =
      Module.finrank ℝ (cappedBoundaryDirectionSubmodule lam mu nu) := by
  intro n
  rw [← positiveBoundary_eq_nonnegativeSpectra]
  have hPos : 0 < coefficient lam mu nu := hOne.symm ▸ Nat.one_pos
  obtain ⟨hLam, hMu⟩ := input_height_le_output_of_coefficient_pos hPos
  have hSum := output_height_le_sum_input_heights_of_coefficient_pos hPos
  exact (finrank_span_twoSidedDirections_shapeBoundary_padding hSum hLam hMu le_rfl).symm

end QtSelection.LR.Hive.Measure
