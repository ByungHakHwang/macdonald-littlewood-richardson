import QtSelection.Geometry.Polygraph.HorizontalDegreeModule

/-!
# Collecting the common bases of the horizontal degrees
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*)

local notation "V" => VerticalRing K ι
local notation "A" => CoordinateRing K ι κ
local notation "H" => horizontalDegreeModule K ι κ
local notation "proj" => horizontalDegreeProjection K ι κ

/-- The homogeneous horizontal modules form an internal direct sum over
the vertical polynomial ring. -/
theorem isInternal_horizontalDegrees : DirectSum.IsInternal H := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro d
    rw [Submodule.disjoint_def]
    intro a had ha
    have hKer : (⨆ (e : ℕ) (_ : e ≠ d), H e) ≤ (proj d).ker := by
      apply iSup₂_le
      intro e hed x hx
      have he : proj e x = x := (mem_horizontalDegreeModule K ι κ e x).mp hx
      change proj d x = 0
      rw [← he, horizontalDegreeProjection_projection, ite_eq_right (Ne.symm hed)]
    have hz : proj d a = 0 := hKer ha
    exact ((mem_horizontalDegreeModule K ι κ d a).mp had).symm.trans hz
  · apply top_unique
    intro a _
    obtain ⟨s, hs⟩ := exists_sum_coordinateRingHomogeneousComponent K ι κ horizontalDegreeWeight a
    rw [← hs]
    apply (⨆ d, H d).sum_mem
    intro d _
    exact le_iSup H d (horizontalDegreeProjection_mem K ι κ d a)

variable {α : ℕ → Type*}

/-- The disjoint union of the bases of all degrees is a vertical basis
of the entire coordinate ring. -/
def collectHorizontalBases (b : ∀ d, Module.Basis (α d) V (H d)) :
    Module.Basis (Σ d, α d) V A :=
  (isInternal_horizontalDegrees K ι κ).collectedBasis b

@[simp]
theorem collectHorizontalBases_apply (b : ∀ d, Module.Basis (α d) V (H d))
    (d : ℕ) (i : α d) :
    collectHorizontalBases K ι κ b ⟨d, i⟩ = (b d i).val := by
  simp [collectHorizontalBases]

/-- Degreewise compatibility with an ideal that is stable under the degree
projections implies compatibility of the collected homogeneous basis. -/
theorem ideal_restrictScalars_eq_span_collectHorizontalBases (b : ∀ d, Module.Basis (α d) V (H d))
    (I : Ideal A) (s : ∀ d, Set (α d))
    (hproj : ∀ d a, a ∈ I → proj d a ∈ I)
    (hI : ∀ d, (I.restrictScalars V).comap (H d).subtype = Submodule.span V (b d '' s d)) :
    I.restrictScalars V = Submodule.span V
      (collectHorizontalBases K ι κ b '' {p : Σ d, α d | p.2 ∈ s p.1}) := by
  let T := Submodule.span V (collectHorizontalBases K ι κ b '' {p : Σ d, α d | p.2 ∈ s p.1})
  apply le_antisymm
  · intro a ha
    have hp : ∀ d, proj d a ∈ T := by
      intro d
      let x : H d := ⟨proj d a, horizontalDegreeProjection_mem K ι κ d a⟩
      have hx : x ∈ Submodule.span V (b d '' s d) := (hI d) ▸
        (show x ∈ (I.restrictScalars V).comap (H d).subtype from hproj d a ha)
      have hSpan : (H d).subtype '' Submodule.span V (b d '' s d) ⊆ T := by
        apply (Submodule.image_span_subset _ _ _).mpr
        rintro _ ⟨i, hi, rfl⟩
        apply Submodule.subset_span
        exact ⟨⟨d, i⟩, hi, collectHorizontalBases_apply K ι κ b d i⟩
      exact hSpan ⟨x, hx, rfl⟩
    obtain ⟨F, hF⟩ := exists_sum_coordinateRingHomogeneousComponent K ι κ horizontalDegreeWeight a
    rw [← hF]
    exact T.sum_mem fun d _ ↦ hp d
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨d, i⟩, hi, rfl⟩
    rw [collectHorizontalBases_apply]
    have hb : b d i ∈ (I.restrictScalars V).comap (H d).subtype := by
      rw [hI d]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    exact hb

end QtSelection.Geometry.Polygraph
