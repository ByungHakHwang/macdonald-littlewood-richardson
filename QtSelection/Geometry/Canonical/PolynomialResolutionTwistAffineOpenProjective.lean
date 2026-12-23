import QtSelection.Geometry.Canonical.PolynomialResolutionTwistCochain
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistAffineRefinement
import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenCohomology

/-!
# Projective sections of the native twist resolution on chart subopens
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory CategoryTheory.Limits
open HomologicalComplex QtSelection.Algebra

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u


attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {m lower len : ℕ}
  {M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower}
  (P : FiniteGradedFreeResolution M len)
  (i : ULift.{u} (Fin (m + 1 + 1)))
  {W : (projectiveSpace R (m + 1)).Opens}
  (hWi : W ≤ twistingCover R (m + 1) i)

local notation "Z" => projectiveSpace R (m + 1)
local notation "C" => polynomialResolutionTwistCochainComplex P
local notation "F" => schemeModuleSectionsOnOpen W

include hWi

/-- Every native twist cochain term has finite free sections on an open
contained in a standard projective chart. -/
theorem polynomialResolutionTwistCochainSubopenSections_finiteFree (p : ℤ) :
    Module.Finite Γ(Z, W) Γ((C).X p, W) ∧ Module.Free Γ(Z, W) Γ((C).X p, W) := by
  by_cases hp : p ≤ 0
  · let n := (-p).toNat
    have hn : -(n : ℤ) = p := by dsimp [n]; omega
    let e₀ : Γ((C).X p, W) ≃ₗ[Γ(Z, W)] Γ(polynomialResolutionTwistTerm P n, W) :=
      ((F).mapIso (polynomialResolutionTwistCochainTermIso P hn)).toLinearEquiv
    let e := e₀.trans (projectiveTwistBiproductSubopenSectionEquiv R m i hWi (P.homogeneousBasis n).degree)
    exact ⟨Module.Finite.equiv e.symm, Module.Free.of_equiv e.symm⟩
  · have h := (F).map_isZero ((C).isZero_of_isStrictlyLE 0 p (by omega))
    let _ : Subsingleton Γ((C).X p, W) := ModuleCat.subsingleton_of_isZero h
    let e : (Fin 0 → Γ(Z, W)) ≃ₗ[Γ(Z, W)] Γ((C).X p, W) := LinearEquiv.ofSubsingleton _ _
    exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩

/-- The same sections are finite projective over the actual ring of the open. -/
theorem polynomialResolutionTwistCochainSubopenSections_finiteProjective (p : ℤ) :
    Module.Finite Γ(Z, W) Γ((C).X p, W) ∧ Module.Projective Γ(Z, W) Γ((C).X p, W) := by
  let h := polynomialResolutionTwistCochainSubopenSections_finiteFree P i hWi p
  let _ : Module.Free Γ(Z, W) Γ((C).X p, W) := h.2
  exact ⟨h.1, inferInstance⟩

end QtSelection.Geometry.Canonical.ProjectiveSpace
