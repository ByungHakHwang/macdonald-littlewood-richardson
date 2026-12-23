import QtSelection.Geometry.Polygraph.Arrangements
import Mathlib.RingTheory.Ideal.Colon

/-!
# Deleting a coordinate through an arrangement colon ideal
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open MvPolynomial

variable (R : Type*) [CommRing R] [IsDomain R] (ι κ : Type*) [DecidableEq ι]

local notation "A" => CoordinateRing R ι κ

/-- An original horizontal coordinate in the polygraph algebra. -/
def originalHorizontalCoordinate (i : ι) : A := originalCoordinates R ι κ (X (i, false))

omit [IsDomain R] in
@[simp]
theorem arrangementSectionEval_originalHorizontalCoordinate {m : ℕ}
    {original : Finset ι} {added : Finset κ}
    (s : ArrangementSection ι κ m original added) (i : ι) :
    arrangementSectionEval R ι κ s (originalHorizontalCoordinate R ι κ i) =
      if i ∈ s.val.2 then 0 else X (i, false) := by
  change eraseHorizontal R ι s.val.2
    (restrict R ι κ s.val.1 (originalCoordinates R ι κ (X (i, false)))) = _
  rw [show restrict R ι κ s.val.1 (originalCoordinates R ι κ (X (i, false))) = X (i, false)
    from DFunLike.congr_fun (restrict_originalCoordinates R ι κ s.val.1) _]
  exact eraseHorizontal_horizontal R ι s.val.2 i

/-- Taking the colon by an original horizontal coordinate deletes that
label from the list allowed to vanish in the arrangement. -/
theorem arrangementIdeal_colon_originalHorizontalCoordinate (m : ℕ)
    (original : Finset ι) (added : Finset κ) (i : ι) :
    (arrangementIdeal R ι κ m original added).colon
      (Ideal.span ({originalHorizontalCoordinate R ι κ i} : Set A)) =
      arrangementIdeal R ι κ m (original.erase i) added := by
  ext a
  rw [Ideal.mem_colon_span_singleton, mem_arrangementIdeal_iff, mem_arrangementIdeal_iff]
  constructor
  · intro ha s
    let s' : ArrangementSection ι κ m original added :=
      ⟨s.val, (s.property.1.trans (Finset.erase_subset _ _)), s.property.2⟩
    have h := ha s'
    rw [map_mul, arrangementSectionEval_originalHorizontalCoordinate] at h
    have hi : i ∉ s'.val.2 := fun himem ↦
      (Finset.mem_erase.mp (s.property.1 himem)).1 rfl
    rw [ite_eq_right hi] at h
    exact (mul_eq_zero.mp h).resolve_right (X_ne_zero _)
  · intro ha s
    rw [map_mul, arrangementSectionEval_originalHorizontalCoordinate]
    by_cases hs : i ∈ s.val.2
    · rw [ite_eq_left hs, mul_zero]
    · let s' : ArrangementSection ι κ m (original.erase i) added :=
        ⟨s.val, (fun j hj ↦ Finset.mem_erase.mpr ⟨fun h ↦ hs (h ▸ hj), s.property.1 hj⟩), s.property.2⟩
      have h := ha s'
      change arrangementSectionEval R ι κ s a = 0 at h
      rw [h, zero_mul]

end QtSelection.Geometry.Polygraph
