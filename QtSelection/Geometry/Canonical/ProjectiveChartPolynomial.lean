import QtSelection.Upstream.NYLL.SchemeTheory.ProjectiveSpace.Basic

/-!
# Polynomial coordinates on a standard projective chart

The coordinate ratios of a projective chart freely generate its actual
degree-zero localization. Dehomogenization is evaluation with the
inverted variable set to one.
-/

noncomputable section

open MvPolynomial HomogeneousLocalization
open AlgebraicGeometry

namespace QtSelection.Geometry.Canonical.ProjectiveCech

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type*) [CommRing R] (n : ℕ) (i : Fin (n + 1))

local notation "P" => MvPolynomial (Fin (n + 1)) R
local notation "B" => MvPolynomial {j : Fin (n + 1) // j ≠ i} R
local notation "L" => Localization.Away (X i : P)
local notation "A" => Away (homogeneousSubmodule (Fin (n + 1)) R) (X i : P)

private def dehomValue (j : Fin (n + 1)) : B :=
  if h : j = i then 1 else X ⟨j, h⟩

private def dehomPolynomial : P →ₐ[R] B :=
  MvPolynomial.aeval (dehomValue R n i)

private theorem dehomPolynomial_pivot : dehomPolynomial R n i (X i) = 1 := by
  rw [dehomPolynomial, MvPolynomial.aeval_X]
  simp [dehomValue]

private def dehomLocalization : L →+* B :=
  IsLocalization.Away.lift (X i) (g := (dehomPolynomial R n i).toRingHom)
    (dehomPolynomial_pivot R n i ▸ isUnit_one)

/-- Evaluate a projective chart fraction by setting its inverted coordinate to one. -/
def chartDehomogenization : A →ₐ[R] B where
  toRingHom := (dehomLocalization R n i).comp (algebraMap A L)
  commutes' r := by
    change dehomLocalization R n i (algebraMap A L (algebraMap R A r)) = _
    rw [show (algebraMap A L (algebraMap R A r)) =
      algebraMap P L (C r) from ProjSpace.val_algebraMap R n i r]
    rw [dehomLocalization, IsLocalization.Away.lift_eq]
    exact (dehomPolynomial R n i).commutes r

private theorem ratio_val_mul_pivot (j : Fin (n + 1)) :
    (ProjSpace.ratio R n i j).val * algebraMap P L (X i) = algebraMap P L (X j) := by
  rw [ProjSpace.ratio, Away.val_mk, Localization.mk_eq_mk']
  simpa only [pow_one] using
    IsLocalization.mk'_spec L (X j) (⟨(X i : P) ^ 1, ⟨1, rfl⟩⟩ :
      Submonoid.powers (X i : P))

theorem chartDehomogenization_ratio (j : {j : Fin (n + 1) // j ≠ i}) :
    chartDehomogenization R n i (ProjSpace.ratio R n i j.1) = X j := by
  have h := congrArg (dehomLocalization R n i) (ratio_val_mul_pivot R n i j.1)
  rw [map_mul] at h
  have hlift (k : Fin (n + 1)) :
      dehomLocalization R n i (algebraMap P L (X k)) =
        dehomPolynomial R n i (X k) :=
    IsLocalization.Away.lift_eq _ _ _
  rw [hlift, hlift, dehomPolynomial_pivot, mul_one, dehomPolynomial,
    MvPolynomial.aeval_X] at h
  change dehomLocalization R n i (ProjSpace.ratio R n i j.1).val = X j
  simpa [dehomValue, j.2] using h

private def chartCoordinates : B →ₐ[R] A :=
  MvPolynomial.aeval (fun j : {j : Fin (n + 1) // j ≠ i} => ProjSpace.ratio R n i j.1)

/-- The degree-zero standard localization is the polynomial algebra on the other coordinates. -/
def projectiveChartPolynomialEquiv : B ≃ₐ[R] A :=
  AlgEquiv.ofBijective (chartCoordinates R n i) ⟨by
    have h : (chartDehomogenization R n i).comp (chartCoordinates R n i) =
        AlgHom.id R B := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [AlgHom.comp_apply, chartCoordinates, MvPolynomial.aeval_X,
        chartDehomogenization_ratio, AlgHom.id_apply]
    exact Function.LeftInverse.injective (g := chartDehomogenization R n i) fun p => by
      simpa only [AlgHom.comp_apply, AlgHom.id_apply] using AlgHom.congr_fun h p, by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← ProjSpace.adjoin_range_ratio R n i,
      Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    rcases eq_or_ne j i with rfl | hj
    · exact ProjSpace.ratio_self R n j ▸ one_mem _
    · exact ⟨MvPolynomial.X ⟨j, hj⟩, MvPolynomial.aeval_X _ _⟩⟩

@[simp] theorem projectiveChartPolynomialEquiv_X (j : {j : Fin (n + 1) // j ≠ i}) :
    projectiveChartPolynomialEquiv R n i (X j) = ProjSpace.ratio R n i j.1 :=
  MvPolynomial.aeval_X _ _

end QtSelection.Geometry.Canonical.ProjectiveCech
