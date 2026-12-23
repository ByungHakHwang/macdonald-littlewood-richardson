import QtSelection.Algebra.SmoothStalkDomain
import QtSelection.Geometry.GraphOpenClosure.StandardSmoothAffine

/-!
# Domain stalks at smooth points over a field
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry

universe u

/-- The stalk at any smooth point of a scheme over a field is an integral domain. -/
theorem isDomain_stalk_of_mem_smoothLocus_over_field {K : Type u} [Field K] {X : Scheme.{u}}
    (π : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFinitePresentation π]
    (x : X) (hx : x ∈ π.smoothLocus) : IsDomain (X.presheaf.stalk x) := by
  obtain ⟨R, A, a, hStd, hOpen, _, hxRange, _⟩ :=
    exists_standardSmoothAffine_neighborhood π x hx ⊤ trivial
  let : Algebra K R := A
  let : Algebra.IsStandardSmooth K R := hStd
  let : IsOpenImmersion a := hOpen
  obtain ⟨y, rfl⟩ := hxRange
  let p : PrimeSpectrum R := y
  let : p.asIdeal.IsPrime := p.isPrime
  let : IsDomain (CommRingCat.of (Localization.AtPrime p.asIdeal)) :=
    isDomain_atPrime_of_smooth K p.asIdeal
  let : IsDomain ((Spec R).presheaf.stalk y) :=
    (Spec.stalkIso R p).commRingCatIsoToRingEquiv.injective.isDomain
      (Spec.stalkIso R p).hom.hom
  exact (asIso (a.stalkMap y)).commRingCatIsoToRingEquiv.injective.isDomain (a.stalkMap y).hom

/-- A scheme smooth over a field has a domain at each of its stalks. -/
theorem isDomain_stalk_of_smooth_over_field {K : Type u} [Field K] {X : Scheme.{u}}
    (π : X ⟶ Spec (CommRingCat.of K)) [Smooth π]
    (x : X) : IsDomain (X.presheaf.stalk x) :=
  isDomain_stalk_of_mem_smoothLocus_over_field π x (by rw [π.smoothLocus_eq_top]; trivial)

end QtSelection.Geometry
