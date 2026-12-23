import QtSelection.LR.Cone.Padding
import QtSelection.LR.Hive.Fulton.General
import QtSelection.LR.Hive.Measure.FiniteCoordinates
import QtSelection.LR.Hive.Measure.Orthant

/-!
# The dimension of the positive support face

For a Littlewood–Richardson boundary of multiplicity one, the boundary
projection and the density coordinates give two linear realizations of
the same active-constraint space. The latter realization is the span of
the nonnegative balanced measures supported on the base hive's edges
and rays.
-/

namespace QtSelection.LR.Hive.Measure

open Set

variable {n : ℕ}

/-- The nonnegative balanced density vectors supported on the positive
edges and rays of a base hive. Densities may vanish on additional edges. -/
def latticeSupportFace (f : Vertex n → ℝ) : Set (DensityIndex n → ℝ) :=
  {z | z ∈ latticeDensitySubmodule n ∧ 0 ≤ z ∧ Function.support z ⊆ support f}

/-- The hive face and the nonnegative balanced measure support face
have equal span dimensions. -/
theorem finrank_latticeSupportFace_eq_hiveFace {f : Vertex n → ℝ}
    (hf : f ∈ Cone.positiveHiveLabels n) :
    Module.finrank ℝ (Submodule.span ℝ (latticeSupportFace f)) =
      Module.finrank ℝ (Submodule.span ℝ (Cone.activeFace (Cone.hiveConstraint n) f)) := by
  rw [latticeSupportFace, ← densityLinear_image_activeFace hf, ← Submodule.map_span]
  apply finrank_map_densityLinear_eq_of_le_normalized
  rw [Cone.span_activeFace_eq_activeKernel _ hf]
  intro g hg
  exact hg (.inl false) (Cone.mem_positiveHiveLabels_iff.mp hf).1

/-- The nonnegative support face spans all signed balanced densities
that vanish outside the support of the base hive. -/
theorem span_latticeSupportFace_eq_supportedSubmodule {f : Vertex n → ℝ}
    (hf : f ∈ Cone.positiveHiveLabels n) :
    Submodule.span ℝ (latticeSupportFace f) =
      Orthant.supportedSubmodule (latticeDensitySubmodule n) (support f) := by
  classical
  let _ : Fintype (DensityIndex n) := Fintype.ofFinite _
  have hBase : Orthant.Nonnegative (latticeDensitySubmodule n) (density f) :=
    ⟨⟨f, (Cone.mem_positiveHiveLabels_iff.mp hf).1, rfl⟩, density_nonnegative hf⟩
  have hFace : latticeSupportFace f =
      {z | Orthant.Nonnegative (latticeDensitySubmodule n) z ∧
        Function.support z ⊆ Function.support (density f)} := by
    ext z
    exact and_assoc.symm
  rw [hFace]
  exact Orthant.span_nonnegative_support_eq _ hBase

/-- The boundary image of the minimal face of a positive hive. -/
def projectedBoundaryFace (h : Hive n ℝ) : Set (HiveBoundary n ℝ) :=
  Cone.boundaryLinearMap n '' Cone.activeFace (Cone.hiveConstraint n) h.val

/-- Projected face dimension agrees with both the hive-face dimension
and the span dimension of its nonnegative balanced support face. -/
theorem finrank_projectedBoundaryFace_eq_hiveFace_and_latticeSupportFace {h : Hive n ℝ}
    (hp : h.val ∈ Cone.positiveHiveLabels n) (hu : Subsingleton (Fibre (boundary h))) :
    Module.finrank ℝ (Submodule.span ℝ (projectedBoundaryFace h)) =
      Module.finrank ℝ (Submodule.span ℝ (Cone.activeFace (Cone.hiveConstraint n) h.val)) ∧
    Module.finrank ℝ (Submodule.span ℝ (projectedBoundaryFace h)) =
      Module.finrank ℝ (Submodule.span ℝ (latticeSupportFace h.val)) := by
  have hBoundary :
      Module.finrank ℝ (Submodule.span ℝ (projectedBoundaryFace h)) =
        Module.finrank ℝ (Submodule.span ℝ (Cone.activeFace (Cone.hiveConstraint n) h.val)) := by
    rw [projectedBoundaryFace, ← Submodule.map_span, Cone.span_activeFace_eq_activeKernel _ hp]
    exact Cone.finrank_boundaryDirections_of_unique hp hu
  exact ⟨hBoundary, hBoundary.trans (finrank_latticeSupportFace_eq_hiveFace hp).symm⟩

/-- The boundary-face dimension is the dimension of the signed
balance equations with all zero edges and rays fixed at zero. -/
theorem finrank_projectedBoundaryFace_eq_supportedSubmodule {h : Hive n ℝ}
    (hp : h.val ∈ Cone.positiveHiveLabels n) (hu : Subsingleton (Fibre (boundary h))) :
    Module.finrank ℝ (Submodule.span ℝ (projectedBoundaryFace h)) =
      Module.finrank ℝ (Orthant.supportedSubmodule (latticeDensitySubmodule n) (support h.val)) := by
  rw [← span_latticeSupportFace_eq_supportedSubmodule hp]
  exact (finrank_projectedBoundaryFace_eq_hiveFace_and_latticeSupportFace hp hu).2

/-- A Littlewood–Richardson triple of multiplicity one gives a unique
positive-input real hive at every rank accommodating the three diagrams. -/
theorem exists_positiveHive_of_coefficient_eq_one {lam mu nu : YoungDiagram}
    (hL : lam.colLen 0 ≤ n) (hM : mu.colLen 0 ≤ n) (hN : nu.colLen 0 ≤ n)
    (hCoeff : coefficient lam mu nu = 1) :
    ∃ h : Hive n ℝ, boundary h = realBoundary (shapeBoundary n lam mu nu) ∧
      h.val ∈ Cone.positiveHiveLabels n ∧ Subsingleton (Fibre (boundary h)) := by
  obtain ⟨h, hBoundary, hUnique⟩ :=
    (coefficient_eq_one_iff_existsUnique_realHive hL hM hN).mp hCoeff
  have hLeft (i : Fin n) : 0 ≤ (boundary h).1 i := by
    rw [hBoundary]
    change 0 ≤ ((lam.rowLen (i : ℕ) : ℤ) : ℝ)
    positivity
  have hRight (i : Fin n) : 0 ≤ (boundary h).2.1 i := by
    rw [hBoundary]
    change 0 ≤ ((mu.rowLen (i : ℕ) : ℤ) : ℝ)
    positivity
  refine ⟨h, hBoundary, Cone.mem_positiveHiveLabels_iff.mpr
    ⟨apply_origin h, h.rhombusConcave, hLeft, hRight⟩, ⟨fun g g' ↦ ?_⟩⟩
  exact Subtype.ext ((hUnique g.val (g.property.trans hBoundary)).trans
    (hUnique g'.val (g'.property.trans hBoundary)).symm)

/-- Positive Littlewood–Richardson support puts both input diagrams in
the rank of the output. Entries carrying the last possible content part
must occur in rows at or below that index. -/
theorem input_height_le_output_of_coefficient_pos {lam mu nu : YoungDiagram}
    (hCoeff : 0 < coefficient lam mu nu) : lam.colLen 0 ≤ nu.colLen 0 ∧ mu.colLen 0 ≤ nu.colLen 0 := by
  change 0 < Nat.card (TauCeti.LRTableau lam nu mu) at hCoeff
  obtain ⟨T⟩ := (Nat.card_pos_iff.mp hCoeff).1
  constructor
  · by_contra! hBad
    have hMem : (nu.colLen 0, 0) ∈ lam := YoungDiagram.mem_iff_lt_colLen.mpr hBad
    have hOuter : (nu.colLen 0, 0) ∈ nu := T.val.le hMem
    exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp hOuter)
  · by_contra! hBad
    let k := nu.colLen 0
    have hMem : (k, 0) ∈ mu := YoungDiagram.mem_iff_lt_colLen.mpr hBad
    have hPart : 0 < mu.rowLen k := YoungDiagram.mem_iff_lt_rowLen.mp hMem
    have hContent : 0 < T.val.content k := by
      rwa [T.property.1]
    rw [T.val.content_apply] at hContent
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hContent
    obtain ⟨hSkew, hEntry⟩ := Finset.mem_filter.mp hp
    have hOuter : p ∈ nu := (YoungDiagram.mem_cells p).mp (Finset.mem_sdiff.mp hSkew).1
    have hRow : p.1 < nu.colLen 0 :=
      (YoungDiagram.mem_iff_lt_colLen.mp hOuter).trans_le (nu.colLen_anti 0 p.2 (Nat.zero_le _))
    have hMax := T.entry_le p.1 p.2
    rw [hEntry] at hMax
    exact (not_lt_of_ge hMax) hRow

/-- At the output rank, the positive boundary face of a coefficient-one
triple has the dimension of the signed balanced vectors on its support. -/
theorem exists_minimalRank_face_finrank_eq_of_coefficient_eq_one {lam mu nu : YoungDiagram}
    (hCoeff : coefficient lam mu nu = 1) :
    let n := nu.colLen 0
    ∃ h : Hive n ℝ, boundary h = realBoundary (shapeBoundary n lam mu nu) ∧
      h.val ∈ Cone.positiveHiveLabels n ∧ Subsingleton (Fibre (boundary h)) ∧
      Module.finrank ℝ (Submodule.span ℝ (projectedBoundaryFace h)) =
        Module.finrank ℝ (Orthant.supportedSubmodule (latticeDensitySubmodule n) (support h.val)) := by
  have hPos : 0 < coefficient lam mu nu := hCoeff.symm ▸ Nat.one_pos
  obtain ⟨hL, hM⟩ := input_height_le_output_of_coefficient_pos hPos
  obtain ⟨h, hBoundary, hp, hu⟩ := exists_positiveHive_of_coefficient_eq_one hL hM le_rfl hCoeff
  exact ⟨h, hBoundary, hp, hu, finrank_projectedBoundaryFace_eq_supportedSubmodule hp hu⟩

/-- The row-capped positive boundary direction space in the ambient
rank of the two input diagrams has the dimension of the balanced
support of the unique hive at the output rank. -/
theorem exists_paddedBoundaryDirection_finrank_eq_of_coefficient_eq_one {lam mu nu : YoungDiagram}
    (hCoeff : coefficient lam mu nu = 1) :
    let n := nu.colLen 0
    let m := lam.colLen 0 + mu.colLen 0
    ∃ h : Hive n ℝ, boundary h = realBoundary (shapeBoundary n lam mu nu) ∧
      h.val ∈ Cone.positiveHiveLabels n ∧ Subsingleton (Fibre (boundary h)) ∧
      Module.finrank ℝ (Submodule.span ℝ (Cone.twoSidedDirections
        (Cone.positiveBoundary m ∩
          {b | Cone.BoundaryTailZero (lam.colLen 0) (mu.colLen 0) m b})
        (realBoundary (shapeBoundary m lam mu nu)))) =
          Module.finrank ℝ (Orthant.supportedSubmodule (latticeDensitySubmodule n) (support h.val)) := by
  have hCoeffPos : 0 < coefficient lam mu nu := hCoeff.symm ▸ Nat.one_pos
  obtain ⟨hL, hR⟩ := input_height_le_output_of_coefficient_pos hCoeffPos
  obtain ⟨h, hBoundary, hp, hu, hDim⟩ := exists_minimalRank_face_finrank_eq_of_coefficient_eq_one hCoeff
  have hn := Cone.output_height_le_sum_input_heights_of_coefficient_pos hCoeffPos
  have hPad := Cone.finrank_span_twoSidedDirections_shapeBoundary_padding hn hL hR le_rfl
  refine ⟨h, hBoundary, hp, hu, hPad.trans ?_⟩
  rw [← hBoundary, Cone.twoSidedDirections_positiveBoundary_of_unique hp hu]
  rw [projectedBoundaryFace, ← Submodule.map_span, Cone.span_activeFace_eq_activeKernel _ hp] at hDim
  rw [← Submodule.map_span, Submodule.span_eq]
  exact hDim

end QtSelection.LR.Hive.Measure
