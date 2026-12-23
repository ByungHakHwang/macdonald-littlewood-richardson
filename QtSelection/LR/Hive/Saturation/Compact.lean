import QtSelection.LR.Hive.Bridge
import QtSelection.Upstream.TauCeti.Hive.Fibre
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Compact real hive fibres

The real hive fibre with fixed boundary is the continuous image of the compact
Tau Ceti fibre under reindexing of the vertices. Consequently continuous
objectives attain a maximum on every nonempty fibre.
-/

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ}

/-- The normalized real hive labels with prescribed boundary slopes. -/
def fibreLabels (b : HiveBoundary n ℝ) : Set (Vertex n → ℝ) :=
  {f | f (Vertex.origin n) = 0 ∧ RhombusConcave f ∧ boundaryMap f = b}

theorem mem_fibreLabels_iff_exists {b : HiveBoundary n ℝ} {f : Vertex n → ℝ} :
    f ∈ fibreLabels b ↔ ∃ h : Fibre b, h.val.val = f := by
  constructor
  · rintro ⟨h0, hRhombi, hBdy⟩
    exact ⟨⟨⟨f, h0, hRhombi⟩, hBdy⟩, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h.val.apply_origin, h.val.rhombusConcave, h.property⟩

/-- Reindexing the fixed-boundary Tau Ceti labels gives the native hive fibre. -/
theorem fibreLabels_eq_image_barycentric (b : HiveBoundary n ℝ) :
    fibreLabels b = (fun f : TauCeti.Hive.Vertex n → ℝ ↦ f ∘ vertexEquiv n) ''
      TauCeti.Hive.realFibre (clockwiseBoundaryEquiv n b) := by
  ext f
  rw [mem_fibreLabels_iff_exists]
  constructor
  · rintro ⟨h, rfl⟩
    let g := hiveEquiv n h.val
    have hg : g.boundary = clockwiseBoundaryEquiv n b :=
      (hiveEquiv_boundary h.val).trans (congrArg (clockwiseBoundaryEquiv n) h.property)
    refine ⟨⇑g, TauCeti.Hive.mem_realFibre_iff.mpr ⟨g, rfl, hg⟩, ?_⟩
    funext p
    exact hiveEquiv_eval h.val p
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨h, rfl, hBdy⟩ := TauCeti.Hive.mem_realFibre_iff.mp hg
    let preimage := (hiveEquiv (R := ℝ) n).symm h
    have hImage : hiveEquiv n preimage = h := (hiveEquiv n).apply_symm_apply h
    have hOriginal : boundary preimage = b := (clockwiseBoundaryEquiv n).injective
      ((hiveEquiv_boundary preimage).symm.trans ((congrArg TauCeti.Hive.boundary hImage).trans hBdy))
    refine ⟨⟨preimage, hOriginal⟩, ?_⟩
    funext p
    rw [← hImage]
    exact (hiveEquiv_eval preimage p).symm

/-- The set of normalized real hive labellings for a fixed boundary is compact. -/
theorem isCompact_fibreLabels (b : HiveBoundary n ℝ) : IsCompact (fibreLabels b) := by
  rw [fibreLabels_eq_image_barycentric]
  exact (TauCeti.Hive.isCompact_realFibre (clockwiseBoundaryEquiv n b)).image
    (continuous_pi fun p ↦ continuous_apply (vertexEquiv n p))

/-- A continuous objective on a nonempty fixed-boundary real hive fibre
attains a maximum at a hive of that fibre. -/
theorem exists_maximizer {b : HiveBoundary n ℝ} (h : Nonempty (Fibre b))
    {objective : (Vertex n → ℝ) → ℝ} (hObjective : Continuous objective) :
    ∃ best : Fibre b, ∀ g : Fibre b, objective g.val.val ≤ objective best.val.val := by
  obtain ⟨h⟩ := h
  obtain ⟨f, hf, hMax⟩ := (isCompact_fibreLabels b).exists_isMaxOn
    ⟨h.val.val, mem_fibreLabels_iff_exists.mpr ⟨h, rfl⟩⟩ hObjective.continuousOn
  obtain ⟨best, rfl⟩ := mem_fibreLabels_iff_exists.mp hf
  exact ⟨best, fun g ↦ hMax (mem_fibreLabels_iff_exists.mpr ⟨g, rfl⟩)⟩

/-- Every real linear objective has an extreme maximizer on a nonempty
fixed-boundary hive fibre. -/
theorem exists_extreme_maximizer {b : HiveBoundary n ℝ} (h : Nonempty (Fibre b))
    (objective : (Vertex n → ℝ) →L[ℝ] ℝ) :
    ∃ best : Fibre b, best.val.val ∈ (fibreLabels b).extremePoints ℝ ∧
      ∀ g : Fibre b, objective g.val.val ≤ objective best.val.val := by
  obtain ⟨best, hMax⟩ := exists_maximizer h objective.continuous
  let maximizers := {f ∈ fibreLabels b | ∀ g ∈ fibreLabels b, objective g ≤ objective f}
  have hExposed : IsExposed ℝ (fibreLabels b) maximizers := fun _ ↦ ⟨objective, rfl⟩
  have hb : best.val.val ∈ maximizers := by
    refine ⟨mem_fibreLabels_iff_exists.mpr ⟨best, rfl⟩, ?_⟩
    intro f hf
    obtain ⟨g, rfl⟩ := mem_fibreLabels_iff_exists.mp hf
    exact hMax g
  obtain ⟨f, hf⟩ := (hExposed.isCompact (isCompact_fibreLabels b)).extremePoints_nonempty ⟨_, hb⟩
  have hf' := hExposed.isExtreme.extremePoints_subset_extremePoints hf
  obtain ⟨g, rfl⟩ := mem_fibreLabels_iff_exists.mp hf.1.1
  exact ⟨g, hf', fun v ↦ hf.1.2 _ (mem_fibreLabels_iff_exists.mpr ⟨v, rfl⟩)⟩

end QtSelection.LR.Hive.Saturation
