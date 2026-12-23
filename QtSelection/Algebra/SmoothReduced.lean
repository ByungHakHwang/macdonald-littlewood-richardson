import QtSelection.Algebra.StandardSmoothReduced

/-!
# Reducedness of smooth algebras over a domain

The principal open cover by standard smooth algebras detects elements
of the original algebra. Each of those localizations is reduced, so the
original algebra is reduced as well.
-/

namespace QtSelection

/-- A smooth algebra over an integral domain is reduced. -/
theorem isReduced_of_smooth (A B : Type*) [CommRing A] [IsDomain A]
    [CommRing B] [Algebra A B] [Algebra.Smooth A B] : IsReduced B := by
  obtain ⟨s, hs, hSmooth⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth A B
  let _ : ∀ b : s, IsReduced (Localization.Away b.1) := fun b ↦ by
    let _ : Algebra.IsStandardSmooth A (Localization.Away b.1) := hSmooth b.1 b.2
    exact isReduced_of_isStandardSmooth A (Localization.Away b.1)
  exact isReduced_of_injective (algebraMap B (∀ b : s, Localization.Away b.1))
    (Localization.algebraMap_injective_of_span_eq_top s hs)

end QtSelection
