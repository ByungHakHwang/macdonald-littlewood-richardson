import QtSelection.Geometry.Canonical.PolynomialResolutionTwistDualTerms
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Quasicoherence of a twist resolution and its canonical dual
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory CategoryTheory.Limits
open CochainComplex

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra CategoryTheory.Abelian.hasFiniteBiproducts


private theorem quasicoherent_of_iso {X : Scheme.{u}} {A B : X.Modules} (e : A ≅ B)
    (h : A.IsQuasicoherent) : B.IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e h

private theorem isQuasicoherent_of_isZero {X : Scheme.{u}} {A : X.Modules} (h : IsZero A) :
    A.IsQuasicoherent := by
  let F : Fin 0 → X.Modules := fun _ => A
  have hFqc : ∀ i, (F i).IsQuasicoherent := fun i => Fin.elim0 i
  have hF : IsZero (⨁ F) := (IsZero.iff_id_eq_zero _).mpr
    (biproduct.hom_ext _ _ fun i => Fin.elim0 i)
  exact quasicoherent_of_iso (hF.iso h) (@isQuasicoherent_finiteSheafBiproduct X (Fin 0) _ F hFqc)

variable {R : Type u} [CommRing R] {m lower length : ℕ}
  {M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower}
  (P : FiniteGradedFreeResolution M length)


/-- All terms of the actual integral cochain resolution are quasicoherent. -/
theorem polynomialResolutionTwistCochainTerm_isQuasicoherent (p : ℤ) :
    ((polynomialResolutionTwistCochainComplex P).X p).IsQuasicoherent := by
  by_cases hp : p ≤ 0
  · let i := (-p).toNat
    have hi : -(i : ℤ) = p := by dsimp [i]; omega
    exact quasicoherent_of_iso (polynomialResolutionTwistCochainTermIso P hi).symm
      (polynomialResolutionTwistTerm_isQuasicoherent P i)
  · exact isQuasicoherent_of_isZero
      ((polynomialResolutionTwistCochainComplex P).isZero_of_isStrictlyLE 0 p (by omega))

/-- All terms of the actual canonical dual complex are quasicoherent. -/
theorem polynomialResolutionTwistDualTerm_isQuasicoherent [Nontrivial R] (hLower : m + 2 ≤ lower)
    (p : ℤ) : ((polynomialResolutionTwistDualComplex P).X p).IsQuasicoherent := by
  by_cases hp : 0 ≤ p
  · let i := p.toNat
    have hi : (i : ℤ) = p := by dsimp [i]; omega
    let F := fun j : Fin (P.homogeneousBasis i).rank => positiveTwistingSheaf R (m + 1)
      (polynomialResolutionTwistComplementDegree P i j)
    have hFqc : ∀ j, (F j).IsQuasicoherent := fun j =>
      QtSelection.Geometry.Cohomology.isQuasicoherent_glueOfCocycle
        (positiveTwistingCocycle R (m + 1) (polynomialResolutionTwistComplementDegree P i j))
        (iSup_twistingCover R (m + 1))
    exact quasicoherent_of_iso (polynomialResolutionTwistDualTermIso P hLower hi)
      (@isQuasicoherent_finiteSheafBiproduct (projectiveSpace R (m + 1)) _ _ F hFqc)
  · let _ : (polynomialResolutionTwistDualComplex P).IsStrictlyGE 0 :=
      polynomialResolutionTwistDualComplex_isStrictlyGE P
    exact isQuasicoherent_of_isZero
      ((polynomialResolutionTwistDualComplex P).isZero_of_isStrictlyGE 0 p (by omega))

end QtSelection.Geometry.Canonical.ProjectiveSpace
