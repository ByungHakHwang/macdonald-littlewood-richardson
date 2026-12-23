import QtSelection.Geometry.AffineFamily.ProjectiveVariableReindex
import QtSelection.Geometry.Canonical.PolynomialAbsoluteCotangentRank
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.SchemeStalkCotangentRank

/-!
# Absolute cotangent rank at an actual projective stalk
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace KaehlerDifferential

namespace QtSelection.Geometry.Canonical

open AffineFamily MonomialChart.Atlas

universe u

set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false
set_option hygiene false
local notation "𝒜" => homogeneousSubmodule (Fin (m + 1)) R
local notation "P" => projectiveSpace R m
local notation "π" => projectiveSpaceToSpec R m ≫ Spec.algebraMap K R
set_option hygiene true

variable (K R : Type u) [CommRing K] [CommRing R] [Nontrivial R] [Algebra K R]
  [Algebra.FormallySmooth K R] [Algebra.EssFiniteType K R]
  [Module.Free R Ω[R⁄K]] (m : ℕ)

omit [Nontrivial R] [Algebra.FormallySmooth K R] [Algebra.EssFiniteType K R] [Module.Free R Ω[R⁄K]] in
/-- Each actual projective stalk is a prime localization of a polynomial
chart, with the isomorphism preserving the original coefficient algebra. -/
theorem exists_projectiveAbsoluteStalkModel (x : P) :
    let S := (P).presheaf.stalk x
    letI : Algebra K S := (structureStalkMap (π) x).hom.toAlgebra
    ∃ (i : Fin (m + 1)) (p : PrimeSpectrum (MvPolynomial {j : Fin (m + 1) // j ≠ i} R)),
      Nonempty (S ≃ₐ[K] Localization.AtPrime p.asIdeal) := by
  have hx : x ∈ ⨆ i : Fin (m + 1), Proj.basicOpen 𝒜 (X i) := by
    rw [iSup_projectiveStandardBasicOpen]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  let I := {j : Fin (m + 1) // j ≠ i}
  let A := MvPolynomial I R
  let b := projectiveStandardChartInclusion R i
  have hr : x ∈ (b).opensRange := by simpa only [b, projectiveStandardChartInclusion_opensRange] using hi
  obtain ⟨a, rfl⟩ := hr
  have hb : b ≫ (π) = Spec.algebraMap K A := by
    rw [← Category.assoc, ← polynomialProjectiveToBase_fin, projectiveStandardChartInclusion_overBase,
      Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  exact ⟨i, a, ⟨affineStalkAlgebraEquiv (π) b hb a⟩⟩

/-- The literal stalk of the polynomial projective scheme has absolute
cotangent rank equal to the base cotangent rank plus the projective dimension. -/
theorem projectiveAbsoluteStalkKaehler_finrank (x : P) :
    let S := (P).presheaf.stalk x
    letI : Algebra K S := (structureStalkMap (π) x).hom.toAlgebra
    Module.finrank S Ω[S⁄K] = Module.finrank R Ω[R⁄K] + m := by
  let S := (P).presheaf.stalk x
  let : Algebra K S := (structureStalkMap (π) x).hom.toAlgebra
  obtain ⟨i, a, ⟨e⟩⟩ := exists_projectiveAbsoluteStalkModel K R m x
  let I := {j : Fin (m + 1) // j ≠ i}
  let A := MvPolynomial I R
  let T := Localization.AtPrime a.asIdeal
  let : Algebra.FormallySmooth K A := Algebra.FormallySmooth.comp K R A
  let : Algebra.EssFiniteType K A := Algebra.EssFiniteType.comp K R A
  let : Algebra.FormallyEtale A T := Algebra.FormallyEtale.of_isLocalization a.asIdeal.primeCompl
  let : Algebra.FormallySmooth K T := Algebra.FormallySmooth.comp K A T
  let : Algebra.EssFiniteType A T := Algebra.EssFiniteType.of_isLocalization T a.asIdeal.primeCompl
  let : Algebra.EssFiniteType K T := Algebra.EssFiniteType.comp K A T
  let : Module.Free T Ω[T⁄K] := Module.free_of_flat_of_isLocalRing
  have hI : Fintype.card I = m := by
    change Fintype.card {j : Fin (m + 1) // ¬ j = i} = m
    rw [Fintype.card_subtype_compl]
    simp
  change Module.finrank S Ω[S⁄K] = _
  exact (finrank_kaehler_eq_of_algEquiv e.symm).symm.trans
    ((finrank_polynomialAbsoluteCotangent_atPrime K R I a.asIdeal).trans (congrArg (_ + ·) hI))

omit [Nontrivial R] [Module.Free R Ω[R⁄K]] in
/-- Over a local coefficient algebra the absolute cotangent rank adds
the projective dimension to the rank of the coefficient algebra. -/
theorem projectiveAbsoluteStalkCotangentRank_of_isLocalRing [IsLocalRing R] (x : P) :
    structureStalkCotangentRank (π) x = algebraCotangentRank K R + m := by
  let : Module.Free R Ω[R⁄K] := Module.free_of_flat_of_isLocalRing
  exact projectiveAbsoluteStalkKaehler_finrank K R m x

end QtSelection.Geometry.Canonical
