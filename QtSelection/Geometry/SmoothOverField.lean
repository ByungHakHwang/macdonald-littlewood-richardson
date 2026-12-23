import QtSelection.Algebra.StandardSmoothReduced
import QtSelection.Geometry.GraphOpenClosure.StandardSmoothAffine

/-!
# Reducedness of schemes smooth over a field
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry

universe u

/-- Every scheme smooth over a field is reduced. -/
theorem isReduced_of_smooth_over_field {K : Type u} [Field K] {X : Scheme.{u}}
    (π : X ⟶ Spec (CommRingCat.of K)) [Smooth π] : AlgebraicGeometry.IsReduced X := by
  let : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x ↦ by
    have hx : x ∈ π.smoothLocus := by
      rw [π.smoothLocus_eq_top]
      trivial
    obtain ⟨R, A, a, hStd, hOpen, _, hRange, _⟩ :=
      exists_standardSmoothAffine_neighborhood π x hx ⊤ trivial
    let : Algebra K R := A
    let : Algebra.IsStandardSmooth K R := hStd
    let : IsOpenImmersion a := hOpen
    let : _root_.IsReduced R := isReduced_of_isStandardSmooth K R
    obtain ⟨y, rfl⟩ := hRange
    exact isReduced_of_injective (a.stalkMap y).hom
      (asIso (a.stalkMap y)).commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk X

end QtSelection.Geometry
