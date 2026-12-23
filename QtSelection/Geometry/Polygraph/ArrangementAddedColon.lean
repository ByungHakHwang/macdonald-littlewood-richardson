import QtSelection.Geometry.Polygraph.Arrangements
import QtSelection.Geometry.Polygraph.Finite
import Mathlib.RingTheory.Ideal.Colon

/-!
# Taking the colon of an arrangement by an added horizontal coordinate
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ : Type*) [DecidableEq ι]

@[simp]
theorem arrangementSectionEval_addedHorizontalCoordinate {m : ℕ}
    {original : Finset ι} {added : Finset κ}
    (s : ArrangementSection ι κ m original added) (t : κ) :
    arrangementSectionEval R ι κ s (additionalCoordinate R ι κ (t, false)) =
      if s.val.1 t ∈ s.val.2 then 0 else X (s.val.1 t, false) := by
  change eraseHorizontal R ι s.val.2
    (restrict R ι κ s.val.1 (additionalCoordinate R ι κ (t, false))) = _
  rw [restrict_additionalCoordinate, eraseHorizontal_horizontal]

variable [IsDomain R] [DecidableEq κ]

/-- The colon by an added horizontal coordinate appends that label to the list
excluded from the available original coordinates. -/
theorem arrangementIdeal_colon_addedHorizontalCoordinate (m : ℕ)
    (original : Finset ι) (added : Finset κ) (t : κ) :
    (arrangementIdeal R ι κ m original added).colon
      (Ideal.span {additionalCoordinate R ι κ (t, false)}) =
      arrangementIdeal R ι κ m original (insert t added) := by
  ext a
  rw [Ideal.mem_colon_span_singleton, mem_arrangementIdeal_iff, mem_arrangementIdeal_iff]
  constructor
  · intro ha s
    have hd : Disjoint s.val.2 (added.image s.val.1) :=
      s.property.2.1.mono_right (Finset.image_subset_image (Finset.subset_insert _ _))
    let r : ArrangementSection ι κ m original added := ⟨s.val, s.property.1, hd, s.property.2.2⟩
    have hFixed : r.val.1 t ∉ r.val.2 := fun himem ↦
      Finset.disjoint_left.mp s.property.2.1 himem
        (Finset.mem_image.mpr ⟨t, Finset.mem_insert_self _ _, rfl⟩)
    have h := ha r
    rw [map_mul, arrangementSectionEval_addedHorizontalCoordinate, ite_eq_right hFixed] at h
    exact (mul_eq_zero.mp h).resolve_right (X_ne_zero _)
  · intro ha s
    rw [map_mul, arrangementSectionEval_addedHorizontalCoordinate]
    by_cases hs : s.val.1 t ∈ s.val.2
    · rw [ite_eq_left hs, mul_zero]
    · have hd : Disjoint s.val.2 ((insert t added).image s.val.1) := by
        apply Finset.disjoint_left.mpr
        intro j hj hj'
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hs hj
        · exact Finset.disjoint_left.mp s.property.2.1 hj (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      let r : ArrangementSection ι κ m original (insert t added) :=
        ⟨s.val, s.property.1, hd, s.property.2.2⟩
      have h := ha r
      change arrangementSectionEval R ι κ s a = 0 at h
      rw [h, zero_mul]

end QtSelection.Geometry.Polygraph
