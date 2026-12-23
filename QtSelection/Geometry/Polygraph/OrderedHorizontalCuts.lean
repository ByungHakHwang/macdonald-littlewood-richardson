import QtSelection.Geometry.Polygraph.Arrangements
import Mathlib.RingTheory.Localization.Ideal

/-!
# Original horizontal coordinate subspaces and their localizations
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι]

local notation "B" => OrderedRing R ι

/-- The ideal imposing the specified original horizontal coordinates. -/
def orderedHorizontalIdeal (T : Finset ι) : Ideal B :=
  Ideal.span ((fun i : ι ↦ (X (i, false) : B)) '' (T : Set ι))

local notation "J" => orderedHorizontalIdeal R ι

theorem ker_eraseHorizontal (T : Finset ι) :
    RingHom.ker (eraseHorizontal R ι T).toRingHom = J T := by
  apply le_antisymm
  · intro a ha
    have he : ((Ideal.Quotient.mkₐ R (J T)).comp (eraseHorizontal R ι T)) =
        Ideal.Quotient.mkₐ R (J T) := by
      apply algHom_ext
      rintro ⟨i, b⟩
      cases b
      · change Ideal.Quotient.mk (J T) (eraseHorizontal R ι T (X (i, false))) =
          Ideal.Quotient.mk (J T) (X (i, false))
        rw [eraseHorizontal_horizontal]
        by_cases hi : i ∈ T
        · rw [ite_eq_left hi, map_zero]
          have hm : (X (i, false) : B) ∈ J T := Ideal.subset_span ⟨i, hi, rfl⟩
          exact (Ideal.Quotient.eq_zero_iff_mem.mpr hm).symm
        · rw [ite_eq_right hi]
      · simp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hq : Ideal.Quotient.mk (J T) (eraseHorizontal R ι T a) = Ideal.Quotient.mk (J T) a :=
      DFunLike.congr_fun he a
    change eraseHorizontal R ι T a = 0 at ha
    rw [← hq, ha, map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change eraseHorizontal R ι T (X (i, false)) = 0
    rw [eraseHorizontal_horizontal, ite_eq_left (show i ∈ T from hi)]

omit [DecidableEq ι] in
@[simp]
theorem orderedHorizontalIdeal_singleton (i : ι) :
    J {i} = Ideal.span ({X (i, false)} : Set B) := by
  simp [orderedHorizontalIdeal]

@[simp]
theorem orderedHorizontalIdeal_insert (T : Finset ι) (i : ι) :
    J (insert i T) = Ideal.span ({X (i, false)} : Set B) ⊔ J T := by
  simp [orderedHorizontalIdeal, Set.image_insert_eq, ← Ideal.span_union]

theorem orderedHorizontalIdeal_isRadical [IsReduced R] (T : Finset ι) :
    (J T).IsRadical := by
  rw [← ker_eraseHorizontal]
  intro a ha
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ha
  change eraseHorizontal R ι T a = 0
  apply IsNilpotent.eq_zero
  refine ⟨n, ?_⟩
  rw [← map_pow]
  exact hn

end QtSelection.Geometry.Polygraph
