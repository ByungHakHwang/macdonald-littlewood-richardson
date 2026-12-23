import Mathlib.RingTheory.Smooth.StandardSmoothOfFree

/-!
# Smooth quotient neighborhoods by a simultaneous localization

A smooth point of an affine quotient has a standard smooth basic neighborhood.
A lift of its denominator cuts out the corresponding ambient basic open and
the original quotient map remains surjective after localizing.
-/

noncomputable section

universe u

namespace QtSelection.Geometry

variable {K A B : Type u} [Field K] [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B]

/-- Extend a rational point to a distinguished open containing it. -/
def rationalPointAway (e : B →ₐ[K] K) {s : B} (hs : e s ≠ 0) :
    Localization.Away s →ₐ[K] K :=
  IsLocalization.Away.liftAlgHom s (f := e) (isUnit_iff_ne_zero.mpr hs)

@[simp] theorem rationalPointAway_algebraMap (e : B →ₐ[K] K) {s : B}
    (hs : e s ≠ 0) (b : B) :
    rationalPointAway e hs (algebraMap B (Localization.Away s) b) = e b :=
  IsLocalization.Away.lift_eq s (isUnit_iff_ne_zero.mpr hs : IsUnit (e.toRingHom s)) b

/-- Map between the two localized algebras at a denominator and its image. -/
def quotientAway (f : A →ₐ[K] B) (s : A) :
    Localization.Away s →ₐ[K] Localization.Away (f s) :=
  IsLocalization.Away.mapₐ _ _ f s

theorem quotientAway_surjective (f : A →ₐ[K] B) (s : A)
    (hf : Function.Surjective f) : Function.Surjective (quotientAway f s) :=
  IsLocalization.Away.mapₐ_surjective_of_surjective (f := f) (Aₚ := Localization.Away s)
    (Bₚ := Localization.Away (f s)) s hf

@[simp] theorem quotientAway_algebraMap (f : A →ₐ[K] B) (s x : A) :
    quotientAway f s (algebraMap A (Localization.Away s) x) =
      algebraMap B (Localization.Away (f s)) (f x) := by
  rw [quotientAway, IsLocalization.Away.mapₐ_apply, IsLocalization.Away.map, IsLocalization.map_eq]
  rfl

/-- For an affine quotient smooth at a rational point, the standard smooth
denominator may be taken as the image of an element of the ambient ring. -/
theorem exists_standardSmooth_quotientAway [Algebra.FinitePresentation K B]
    (f : A →ₐ[K] B) (hf : Function.Surjective f) (e : B →ₐ[K] K)
    (hSmooth : letI := RingHom.ker_isPrime e.toRingHom
      Algebra.IsSmoothAt K (RingHom.ker e.toRingHom)) :
    ∃ s : A, e (f s) ≠ 0 ∧ Algebra.IsStandardSmooth K (Localization.Away (f s)) := by
  let : (RingHom.ker e.toRingHom).IsPrime := RingHom.ker_isPrime e.toRingHom
  let : Algebra.IsSmoothAt K (RingHom.ker e.toRingHom) := hSmooth
  obtain ⟨t, ht, hSm⟩ :=
    Algebra.IsSmoothAt.exists_notMem_isStandardSmooth K (RingHom.ker e.toRingHom)
  obtain ⟨s, rfl⟩ := hf t
  exact ⟨s, ht, hSm⟩

end QtSelection.Geometry
