import QtSelection.Algebra.PolynomialLocalDepth
import QtSelection.Geometry.GraphOpenClosure.StandardSmoothAffine
import QtSelection.Geometry.Punctual.FlatQuasiFiniteStalkDepth
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Cohen–Macaulay stalks of smooth schemes over a field
-/

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry

universe u

/-- A prime stalk of a standard smooth algebra over a field is Cohen–Macaulay. -/
theorem localDepth_atPrime_eq_ringKrullDim_of_standardSmooth (K : Type u) [Field K]
    {R : Type u} [CommRing R] [Algebra K R] [Algebra.IsStandardSmooth K R]
    (P : Ideal R) [P.IsPrime] :
    (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime P) (Localization.AtPrime P)) : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime P) := by
  have hSmooth : (algebraMap K R).IsStandardSmooth :=
    RingHom.isStandardSmooth_algebraMap.mpr inferInstance
  obtain ⟨n, g, _, hEtale⟩ := hSmooth.exists_etale_mvPolynomial
  let A := MvPolynomial (Fin n) K
  let : Algebra A R := g.toAlgebra
  let : Algebra.Etale A R := hEtale
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  exact QtSelection.Algebra.localDepth_atPrime_eq_ringKrullDim_of_flat_quasiFinite P
    (QtSelection.Algebra.localDepth_atPrime_mvPolynomial_eq_ringKrullDim K (Fin n) (P.under A))

/-- Every stalk of a smooth scheme over a field is Cohen–Macaulay. -/
theorem stalk_depth_eq_ringKrullDim_of_smooth {K : Type u} [Field K] {X : Scheme.{u}}
    (π : X ⟶ Spec (CommRingCat.of K)) [Smooth π] (x : X) :
    (IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)) : WithBot ℕ∞) =
      ringKrullDim (X.presheaf.stalk x) := by
  have hx : x ∈ π.smoothLocus := by rw [π.smoothLocus_eq_top]; trivial
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨R, A, a, hStd, hOpen, _, hRange, _⟩ :=
    exists_standardSmoothAffine_neighborhood π x hx ⊤ trivial
  let : Algebra K R := A
  let : Algebra.IsStandardSmooth K R := hStd
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  obtain ⟨y, rfl⟩ := hRange
  let Q : PrimeSpectrum R := y
  have : IsIso (a.stalkMap y) := (IsOpenImmersion.iff_isIso_stalkMap.mp hOpen).2 y
  let e := ((Spec.stalkIso R Q).symm ≪≫ (asIso (a.stalkMap y)).symm).commRingCatIsoToRingEquiv
  exact QtSelection.Algebra.localDepth_eq_ringKrullDim_of_ringEquiv e
    (localDepth_atPrime_eq_ringKrullDim_of_standardSmooth K Q.asIdeal)

end QtSelection.Geometry
